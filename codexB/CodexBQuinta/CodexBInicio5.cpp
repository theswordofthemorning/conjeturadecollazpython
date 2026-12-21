// Codex B. Los prefijos cuyo resto ya paga otra visita al mismo precio.
#define main primera
#include "CodexBQuinta.cpp"
#undef main
constexpr int LIM=14, MARGEN=6;
struct Cribar:Invertir{
    using Invertir::Invertir;
    int k,lim;
    Hist total,queda,borra,confirma;
    // Se elige la palabra y se calcula el resto al final.
    void recorrido(int l,N z,int p,int d,G c){
        if(vale(B+p,l+d))return;
        if(p==k){
            N m=tres[k];
            N a=(N(c%m)+m-N((G(z)<<d)%m))%m;
            N u=N(G(a)*inverso[k][l+d]%m);
            N h=descarta[u];
            total[l+d]++;
            if(h==0||h>N(k))queda[l+d]++;
            return;
        }
        if(l+d+k-p<lim)recorrido(l,z,p,d+1,2*c);
        recorrido(l,z,p+1,d+1,2*c+tres[p]);
    }
    // Otra cuenta. Al añadir un impar se levanta un trito. Se descartan
    // las exclusiones globales previas y se comprueba lo que queda.
    void levantar(int l,G z,N u,int p){
        if(l+k-p>lim)return;
        assert(z<(G(1)<<115));
        if(l+k-p<lim)levantar(l+1,2*z,u,p);
        int j=(5-N(z%3))%3;
        if((l%2)&&j)j=3-j;
        z+=G(j)<<l;
        u+=tres[p]*j;
        assert(z%3==2&&u<tres[p+1]);
        if(p+1==k){
            if(l+1>lim-MARGEN){
                if(descarta[u]==k)borra[l+1]++;
                if(!descarta[u]||descarta[u]>k)confirma[l+1]++;
            }
            return;
        }
        if(!descarta[u]||descarta[u]>p+1)
            levantar(l+1,(2*z-1)/3,u,p+1);
    }
    void hacer(N w,int r,N t,const string& a){
        ifstream f(a+"/tritos_"+to_string(r)+"_"+to_string(t),ios::binary);
        f.read(reinterpret_cast<char*>(descarta.data()),descarta.size());
        assert(f&&f.peek()==EOF);
        H=0;
        for(int i=1;i<=LIM;i++){
            int l=B;
            while(vale(B+i,l+1))++l;
            H=max(H,l+MARGEN-i);
        }
        assert(H<FIN);
        primeras(0,0,w);
        for(k=1;k<=LIM;k++){
            lim=B;
            while(vale(B+k,lim+1))++lim;
            lim+=MARGEN;
            assert(lim<=FIN);
            total=queda=borra=confirma=Hist(FIN+1,0);
            for(auto [l,z]:anclas)
                if(l+k<=lim)recorrido(l,z,0,0,0);
            for(auto [l,z]:anclas)levantar(l,z,0,0);
            assert(queda==confirma);
            for(int l=lim-MARGEN+1;l<=lim;l++)
                cout<<r<<','<<t<<','<<k<<','<<l<<','<<total[l]<<','
                    <<queda[l]<<','<<borra[l]<<'\n';
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    K=16;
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
    cout<<"padre,t0,k,l,total,queda,borra\n";
    for(auto [r,t,a,b]:vector<tuple<N,N,int,int>>{
        {524287,32521,4,20},{458751,1671467,4,20},
        {327679,149333,0,14},{327679,160268,0,14}}){
        A=a;B=b;
        N w=r+589824*t;
        for(int j=0;j<A;j++)w=(3*w+1)/2;
        Cribar(modulo).hacer(w,r,t,argv[1]);
    }
    return 0;
}
