// Recuento por parejas de decisiones módulo 9 y tres levantamientos simultáneos.
// La tabla sólo guarda dos unidades de cada seis.
// g++ -O3 -std=c++17 -fopenmp cobertura.cpp -o cobertura
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
#include <omp.h>
using U=uint64_t;
using R=uint8_t;
constexpr U pow3(int a) {return a?3*pow3(a-1):1;}
constexpr int shifts[]={-1,1,0,-1,1,2,-1,3,0};
static auto start_time=std::chrono::steady_clock::now();
static void progress(const char* what,int k) {
    std::cerr << what << ' ' << k << " s=" << std::chrono::duration<double>(
      std::chrono::steady_clock::now()-start_time).count() << std::endl;
}

struct Trio {R d[3];};
static_assert(sizeof(Trio)==3);
constexpr int top=16;
struct Result {
    struct Row { U n=0,mx=0,sum=0; };
    Row miss[top+1];
    std::vector<std::pair<int,U>> last;
    inline void add(int k,U y) {
        auto &r=miss[k]; r.n++; r.mx=std::max(r.mx,y); r.sum+=y;
        if (k>=14 && last.size()<1024) last.emplace_back(k,y);
    }
    void append(const Result &o) {
        for (int k=0;k<=top;k++) {
            auto &r=miss[k]; auto &s=o.miss[k];
            r.n+=s.n; r.mx=std::max(r.mx,s.mx); r.sum+=s.sum;
        }
        if (last.size()<=1024) last.insert(last.end(),o.last.begin(),o.last.end());
    }
};

template<int E,int K> struct Level {
    static constexpr U p=pow3(E), x=574085%p, m=pow3(E+K), n=m/9, block=n/3;
    static_assert(E>=4 && x%9==2);
    std::unique_ptr<Trio[]> tab{new Trio[2*block]()};
    inline Trio &row(U pos,bool B, int &digit) const {
        digit=int(pos>=block)+int(pos>=2*block);
        return tab[(B?block:0)+pos-digit*block];
    }
    inline R& at(U pos,bool B) const {
        int d; auto &r=row(pos,B,d);return r.d[d];
    }
    inline int read(U y) const {
        int s=shifts[y%9];
        U z=(y<<s)%m;
        return s+int(at(z/9,z%9==8));
    }
    // Segundo acceso deliberadamente distinto, calculando el salto forzado paso a paso.
    inline int checkread(U y) const {
        int s=0;
        while (y%9!=2 && y%9!=8) {
            y+=y;
            if (y>=m) y-=m;
            if (++s>3) std::abort();
        }
        return s+tab[(y%9==8?block:0)+(y/9)%block].d[(y/9)/block];
    }
    // Averiguar las tres distancias a la vez. El triplete se lee contiguo.
    inline unsigned filter(U y,int left,int steps,unsigned mask) const {
        int s=shifts[y%9]; if (s>left) return mask;
        U z=(y<<s)%m;
        int d; const auto &r=row(z/9,z%9==8,d);
        int a=(steps+s)&1; int b=(d+1+a)%3, c=(d+2-a)%3;
        int h=left-s;
        unsigned bad=unsigned(r.d[d]>h) | (unsigned(r.d[b]>h)<<1) | (unsigned(r.d[c]>h)<<2);
        return mask&bad;
    }
    static constexpr U inverse64() {
        for (U i=1;i<64;i+=2) if (((i*n)&63)==1) return i;
        return 0;
    }
    static constexpr U prev(U cur){
        U d=cur+n-14; U c=(-d*inverse64())&63;
        U i=(d+c*n)>>6;
        return i>=n?i-n:i;
    }
    void fill(const Level<E,K-1>* old) {
        constexpr U seg=p/9, first=x/9;
        U errors=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:errors)
        for(U t=0;t<n/seg;t++){
            U cur=first+t*seg;
            int a=0;
            for (U l=1;l<=seg;l++) {
                U i=prev(cur), j=4*i%n;
                int b=std::min(255,4+a);
                if constexpr (K>0) b=std::min(b,1+old->read((6*j+5)%(m/3)));
                a=std::min(255,2+b);
                if constexpr (K>0) a=std::min(a,1+old->read((6*i+1)%(m/3)));
                if (l==seg) a=0;
                at(i,false)=R(a); at(j,true)=R(b);
                cur=i;
            }
            errors+=(cur%seg!=first);
        }
        progress("llenada",K);
        int maxd=0;
        #pragma omp parallel for schedule(static) reduction(max:maxd) reduction(+:errors)
        for (U i=0;i<n;i++) {
            for (int B=0;B<=1;B++){
                U y=9*i+(B?8:2);
                U z=y+y; if(z>=m) z-=m;
                int d=std::min(255,1+checkread(z));
                if constexpr (K>0) d=std::min(d,1+old->checkread(z/3));
                if (y%p==x) d=0;
                errors+=(at(i,B)!=d);
                maxd=std::max(maxd,std::min(255,d+(B?1:3)));
            }
        }
        std::cout<<"tabla,"<<K<<','<<2*m/3<<','<<maxd<<','<<errors<<'\n'<<std::flush;
        progress("comprobada",K);
        if(errors) throw std::runtime_error("Falla en el ciclo o en Bellman");
    }
};
template<int E,int K> std::unique_ptr<Level<E,K>> build() {
    // Reservar el nivel nuevo después de completar todos los niveles anteriores.
    if constexpr (K>0) {
        auto prev=build<E,K-1>();
        auto tab=std::make_unique<Level<E,K>>();
        tab->fill(prev.get());
        return tab;
    } else {
        auto tab=std::make_unique<Level<E,K>>();
        tab->fill(nullptr);
        return tab;
    }
}

template<int E,int C> struct Count {
    const Level<E,C>* tab;
    int hmax,limit;
    // Sólo para padres pendientes. Toda solución nueva debe usar los K impares.
    template<int K> unsigned solve(U y,int h,unsigned mask) const {
        if constexpr(K==C) {
            return tab->filter(y,h,hmax-h,mask);
        } else {
            constexpr U m=pow3(E+K);
            for (int left=h-1;left>=K-1;--left) {
                y+=y; if(y>=m) y-=m;
                if(y%9==4 || y%9==7) {
                    mask=solve<K-1>(y/3,left,mask);
                    if (!mask) break;
                }
            }
            return mask;
        }
    }
    template<int K> void open(U y,Result &out) const {
        out.add(K,y);
        if constexpr (K<top) {
            if(K>=limit) return;
            auto mask=solve<K+1>(y,hmax,7);
            for(int b=0;b<3;b++) if(mask&(1u<<b)) open<K+1>(y+b*pow3(E+K),out);
        }
    }
    Result run() const {
        Result total;
        constexpr U m=pow3(E+C);
        // Las preimágenes forzadas de A son tres. Las de B, una.
        #pragma omp parallel
        {
            Result partial;
            #pragma omp for schedule(dynamic,4096)
            for(U i=0;i<m/9;i++) for(int B=0;B<=1;B++) {
                int d=tab->at(i,B);
                int end=(B?1:3);
                if (d+end<=hmax) continue;
                U y=9*i+(B?8:2);
                for(int s=0;s<=end;s++) {
                    if(d+s>hmax) open<C>(y,partial);
                    y=(y+(y&1)*m)/2;
                }
            }
            #pragma omp critical
            total.append(partial);
        }
        return total;
    }
};
template<int E,int C> void test(int h,int k) {
    if (h<0 || h>254 || k<C || k>top) throw std::runtime_error("Límites");
    auto tab=build<E,C>();
    auto r=Count<E,C>{tab.get(),h,k}.run();
    for(int j=C;j<=k;j++){
        auto t=r.miss[j];
        std::cout<<"falta,"<<j<<','<<2*pow3(E+j)/3<<','<<t.n<<','<<t.mx<<','<<t.sum<<'\n';
    }
    std::sort(r.last.begin(),r.last.end());
    for (auto [j,y]:r.last) if(r.miss[j].n<=1024) std::cout<<"ultimo,"<<j<<','<<y<<'\n';
    progress("fin",k);
}
int main(int argc,char**argv){
    if (argc!=5) {
        std::cerr<<"uso: cobertura pequeno|medio|padre H K hilos\n"; return 2;
    }
    int h=std::stoi(argv[2]), k=std::stoi(argv[3]), t=std::stoi(argv[4]);
    if(t<1 || t>256) return 2;
    omp_set_num_threads(t);
    std::string mode=argv[1];
    if(mode=="pequeno") test<5,2>(h,k);
    else if(mode=="medio") test<8,4>(h,k);
    else if(mode=="padre") test<13,8>(h,k);
    else return 2;
}
