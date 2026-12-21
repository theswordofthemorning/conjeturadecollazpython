// Codex B. Reuniones inmediatas por resto. Sólo se guardan los aciertos.
#define main primera
#include "CodexBQuinta.cpp"
#undef main

constexpr int D=22;
struct Aciertos:Invertir{
    using Invertir::Invertir;
    int k,lim;
    // A. La palabra se traduce en una clase ternaria al terminar.
    vector<N> ac;
    void ultimo(int l,N z,int p,int d,G c){
        if(vale(B+p,l+d)){
            if(p==k){
                assert(l+d==lim);
                N m=tres[p];
                N a=(N(c%m)+m-N((G(z)<<d)%m))%m;
                ac.push_back(N(G(a)*inverso[p][l+d]%m));
            }
            return;
        }
        if(p==k)return;
        ultimo(l,z,p+1,d+1,2*c+tres[p]);
        if(l+d+k-p<lim)ultimo(l,z,p,d+1,2*c);
    }
    // B. Una clase se construye un trito a la vez.
    vector<N> alza;
    void tritos(int l,G z,N u,int p){
        if(vale(B+p,l)){
            if(p==k)alza.push_back(u);
            return;
        }
        if(p>=k)return;
        for(;l+k-p<=lim;l++,z*=2){
            assert(z<(G(1)<<116));
            int j=(5-N(z%3))%3;
            if((l%2)&&j)j=3-j;
            G v=z+(G(j)<<l);
            assert(v%3==2);
            tritos(l+1,(v-1+v)/3,u+tres[p]*j,p+1);
        }
    }
    Hist prev[D+1];
    // Método de consulta por grupos de tres cifras adicionales.
    vector<unsigned char> res;
    void hacer(N w,int r,N t,const string& a){
        ifstream f(a+"/tritos_"+to_string(r)+"_"+to_string(t),ios::binary);
        f.read(reinterpret_cast<char*>(descarta.data()),descarta.size());
        assert(f&&f.peek()==EOF);
        H=B;
        while(vale(B+D,H+D+1))H++;
        primeras(0,0,w);
        res=vector<unsigned char>(tres[18],0);
        for(k=17;k<=D;k++){
            lim=B;
            while(vale(B+k,lim+1))lim++;
            assert(lim<70);
            if(vale(B+k-1,lim-1))continue;
            ac.clear();alza.clear();
            for(auto [l,z]:anclas)if(l+k<=lim){
                ultimo(l,z,0,0,0);
                tritos(l,z,0,0);
            }
            assert(ac==alza);
            N antes=ac.size(),fin=0;
            sort(ac.begin(),ac.end());
            ac.erase(unique(ac.begin(),ac.end()),ac.end());
            for(auto u:ac){
                if(descarta[u%tres[16]])continue;
                bool ya=false;
                for(int j=17;j<k&&!ya;j++)
                    if(!prev[j].empty())
                        ya=binary_search(prev[j].begin(),prev[j].end(),u%tres[j]);
                if(ya)continue;
                prev[k].push_back(u);
            }
            // Contraste. Capa densa en 18 y capas superiores en orden inverso.
            if(k<=18){
                for(N u:alza){
                    if(descarta[u%tres[16]])continue;
                    if(res[u])continue;
                    for(;u<tres[18];u+=tres[k])res[u]=1;
                    fin++;
                }
            }else{
                // Marca cada clase en una de las 81 prolongaciones de un resto.
                // El índice en 18 se guarda sólo donde se necesita.
                fill(res.begin(),res.end(),0);
                for(int d=17;d<=18;d++)for(N x:prev[d])
                    for(N u=x;u<tres[18];u+=tres[d])res[u]=d;
                for(N u:alza)
                    if(!descarta[u%tres[16]]){
                        N m=u%tres[18];
                        if(!res[m])res[m]=k;
                    }
                vector<uint32_t> pos(tres[18]/3+1,0);
                vector<G> mascara(1,0);
                // Se procesa un trito libre de 18 por vez.
                for(int a=0;a<3;a++){
                    fill(pos.begin(),pos.end(),0);
                    mascara.resize(1);
                    auto anotar=[&](N u,int d){
                        if((u/tres[17])%3!=N(a)||descarta[u%tres[16]])return;
                        N m=u%tres[18];
                        if(res[m]!=k)return;
                        N i=u%tres[17];
                        if(!pos[i]){pos[i]=mascara.size();mascara.push_back(0);}
                        auto& e=mascara[pos[i]];
                        N h=u/tres[18];
                        if(d==k){
                            if(!(e&(G(1)<<h)))fin++;
                            e|=G(1)<<h;
                        }else{
                            for(;h<tres[k-18];h+=tres[d-18])e|=G(1)<<h;
                        }
                    };
                    for(int d=19;d<k;d++)for(N u:prev[d])anotar(u,d);
                    for(N u:alza)anotar(u,k);
                }
            }
            assert(fin==prev[k].size());
            cout<<r<<','<<t<<','<<k<<','<<lim<<','<<antes<<','<<ac.size()<<','<<fin<<endl;
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    K=D;
    tres[0]=1;
    for(int i=1;i<=40;i++)tres[i]=tres[i-1]*3;
    modulo=tres[K];
    for(int i=1;i<=K;i++){
        inverso[i][0]=1;
        for(int j=1;j<=71;j++){
            N v=inverso[i][j-1];
            inverso[i][j]=(v+(v%2)*tres[i])/2;
        }
    }
    cout<<"padre,t0,k,l,total,distintos,nuevos\n";
    for(auto [r,t,a,b]:vector<tuple<N,N,int,int>>{
        {524287,32521,4,20},{458751,1671467,4,20},
        {327679,149333,0,14},{327679,160268,0,14}}){
        A=a;B=b;
        N w=r+589824*t;
        for(int j=0;j<A;j++)w=(3*w+1)/2;
        Aciertos(tres[16]).hacer(w,r,t,argv[1]);
    }
    return 0;
}
