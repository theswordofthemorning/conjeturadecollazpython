// Corte en W+h+2 impares, incluyendo columnas ternarias de cualquier
// profundidad. Datos por prefijo de la visita y por desplazamiento.
#define ENERGIA_SIN_MAIN
#include "energiaGlobal.cpp"

namespace centros {
using namespace energia;
using I=__int128_t;
using Par=pair<int,int>;
const Par casos[]={{4,729},{5,1458},{2,1215},{3,162},{5,2187},{6,729},
                   {6,1458},{4,486},{5,972},{3,1458},{4,324}};
struct Tabla {
    vector<Cuenta> a;
    int minimo,maximo;
    bool aviso;
    void leer(const string &nombre,int izq,int der,bool f) {
        minimo=izq;maximo=der;aviso=f;
        a.resize((maximo-minimo+1)*(f?4:2)*(B+2));
        ifstream entrada(nombre,ios::binary);
        entrada.read(reinterpret_cast<char*>(a.data()),sizeof(Cuenta)*a.size());
        assert(entrada && entrada.peek()==EOF);
    }
    Cuenta obtener(int w,int resto,bool veto,int e) const {
        if (e<0) return {};
        assert(minimo<=w && w<=maximo && (resto || w==10));
        int c=(resto==1);
        if (aviso) c=2*c+int(veto);
        auto i=(c*(maximo-minimo+1)+w-minimo)*(B+2);
        return a[i+min(B+1,e)];
    }
} c16,c32;
Cuenta neta_base;

void cargar(const string &ruta) {
    c16.leer(ruta+"/desde16.bin",10,26,false);
    c32.leer(ruta+"/desde32.bin",21,42,true);
    ifstream f(ruta+"/base.txt");
    string k,v;
    while (f>>k>>v && k!="neta") {}
    assert(k=="neta");
    for (auto a:v) {
        A t=a-'0';
        assert(t<10);
        for (auto &d:neta_base.c) {
            t+=10*A(d);
            d=U(t);
            t>>=64;
        }
        assert(t==0);
    }
}

struct Franja {
    int bajo,alto;
    Franja(I d,int g,int pares) {
        const I den=tres[16+max(0,-g)];
        const I num=d*65536;
        if (8*num< -5*den || 2*num>pares*den+2*I(65536)*den/I(tres[17])) {
            bajo=1; alto=0;
            return;
        }
        alto=int((8*num+5*den)*128/den);
        // Quitar 2^16/3^17 antes de redondear hacia arriba.
        const I a=1024*(num*I(tres[17])-65536*den);
        const I b=den*I(tres[17]);
        bajo=a<=0?0:max(0,int((a+b-1)/b)-pares);
    }
};

bool elegible(int v) {
    Estado x={tres[16]*v,0,16};
    Estado otros[6];
    bool libre[6]={};
    for (int h=0;h<6;h++) otros[h]={tres[15-h]*v,0,15-h};
    for (int j=16;j<32;j++) {
        x=x.elevar(j,0);
        if (!x.pasa(j+1)) return false;
        for (int h=0;h<6;h++) if (!libre[h]) {
            Estado y=otros[h].elevar(j,0);
            if (!y.pasa(j+1)) {libre[h]=true;continue;}
            if (y.w>=x.w) {
                A z=tres[y.w-x.w]*x.v;
                if (z>=y.v && z-y.v<(A(1)<<(y.w-x.w))) return false;
            }
            otros[h]=y;
        }
    }
    return true;
}

void atajos(const string &ruta) {
    vector<bool> acepta(65537);
    for (int v=1;v<=65536;v++) acepta[v]=elegible(v);
    assert(count(acepta.begin(),acepta.end(),true)==25339);
    ofstream f(ruta+"/interseccion.csv");
    f<<"g,D,antes,despues\n";
    for (auto [g,d]:casos) {
        assert(d%int(tres[g])==0);
        Franja limite(d,g,150);
        assert(limite.alto<=B);
        Cuenta todo{},resto{};
        for (int v=1;v<=65536;v++) {
            A y=tres[16-g]*v-d/tres[g]-1;
            int w=16-g,carga=0;
            bool veto=false;
            for (int j=16;j<32;j++) {
                veto|=(w==piso[j]);
                int r=y%3;
                int bit=y%2;
                if (w+bit<piso[j+1] || (!bit && r==1 && veto)) {
                    carga=limite.alto+1;break;
                }
                if (r==1) veto=false;
                if (!bit) carga+=coste[j][w].abajo/32;
                if (carga>limite.alto) break;
                w+=bit;
                y=bit?(3*y+1)/2:y/2;
            }
            if (carga>limite.alto) continue;
            Cuenta n=c32.obtener(w,y%3,veto,limite.alto-carga);
            n.quitar(c32.obtener(w,y%3,veto,limite.bajo-1-carga));
            todo.agregar(n);
            if (acepta[v]) resto.agregar(n);
        }
        f<<g<<','<<d<<','<<todo<<','<<resto<<'\n';
    }
    f.close();assert(f);
}

void cuenta(ostream &f,int a,int i) {
    // λ=2^(4+i)/9. Se usa el representante t=1, para que y>0.
    const int k=20+i;
    const I pot=I(1)<<(4+i);
    const I z=(I(a+9)<<k);
    const I r=z%9;
    const int pares=143+i;
    const int desde=-int((5*pot+8*r)/72);
    const int hasta=int(((pot*pares-2*r)*I(tres[17])+2*pot*65536)/(18*I(tres[17])));
    const A X=tres[16]*(a+9);
    int limite[36]={};
    for (int j=0;j<=k;j++)
        while (tres[limite[j]]*pot<(A(9)<<j)) ++limite[j];
    U no=0,protegida=0,ceros=0,recortadas=0;
    Cuenta gasto{};
    I sumaD=0;
    for (int s=desde;s<=hasta;s++) {
        A y=A(z/9-1-s);
        if (y%2==0) continue;
        int w=0;
        bool bien=true,aviso=false;
        for (int j=0;j<k;j++) {
            if (j && w==limite[j]) aviso=true;
            if (aviso && y%3==1) {
                if (y%2==0) { bien=false;break; }
                aviso=false;
            }
            w+=y%2;
            if (w<limite[j+1]) {bien=false;break;}
            y=y%2?(3*y+1)/2:y/2;
        }
        if (!bien) continue;
        int g=18-w;
        assert(g<=5 && g>=18-k);
        I D=I(X*tres[max(-g,0)])-I((y+1)*tres[max(g,0)]);
        if (!D) {
            if (g>0) ++protegida; else ++ceros;
            continue;
        }
        Franja op(D,g,pares);
        if (op.bajo>op.alto) continue;
        ++no;
        sumaD+=D;
        Cuenta b=neta_base;
        if (w-2<=26) {
            b=c16.obtener(w-2,y%3,false,op.alto);
            b.quitar(c16.obtener(w-2,y%3,false,min(B,op.bajo-1)));
        }
        if (!b.menor(neta_base)) {b=neta_base;++recortadas;}
        gasto.agregar(b);
    }
    assert(I(int64_t(sumaD))==sumaD);
    f<<a<<','<<i<<','<<desde<<','<<hasta<<','<<protegida<<','<<ceros<<','
     <<no<<','<<int64_t(sumaD)<<','<<recortadas<<','<<gasto<<'\n';
}
} // namespace centros

int main(int argc,char **argv) {
    using namespace centros;
    if (argc!=4) throw invalid_argument("precios directorio corte");
    int h=stoi(argv[3]);
    if (h<1 || h>15) throw invalid_argument("corte de 1 a 15");
    const string ruta=argv[2];
    iniciar(argv[1]);
    cargar(ruta);
    atajos(ruta);
    ofstream f(ruta+"/centros.csv");
    f<<"a,i,desde,hasta,positivos,ceros,otros,sumaD,recortados,gasto\n";
    for (int a:{1,4,5,7,8}) for (int i=0;i<h;i++) cuenta(f,a,i);
    f.close();assert(f);
}
