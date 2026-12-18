// Diagnóstico finito de la subfamilia construida en ATOMOS.md.
// Se usa con la unión de órbitas de plazos.cpp, antes de insertar el origen.
struct Atomos {
    using grande = __uint128_t;
    static constexpr int FINAL = 110;
    struct Fila {
        int peso=0, h=0, l=0;
        entero encuentros=0, filtrados=0, unicos=0, primero=0, visitante=0, piloto=0;
    };
    std::array<Fila, FINAL+1> datos{};
    std::vector<int> cantidades;
    Atomos() : cantidades(6800) {
        for (int t=16;t<=FINAL;t++) {
            auto &f=datos[t];
            grande dos=grande(1)<<t, tres=1;
            while (tres<dos) {
                tres*=3;
                f.peso++;
            }
            f.peso++;
            assert(tres>dos && tres<3*dos);
            f.h=tres*2<dos*3 ? 1 : (tres*4<dos*9 ? 2 : 3);
            while ((dos<<f.l)<3*tres) f.l++;
            assert(2<=f.l && f.l<=4);
        }
    }

    void considera(entero n,int id,int tres,int j,int d,
                   const std::vector<entero> &ruta,const Vistos &vistos) {
        const int t=j-1;
        if (t<16 || t>FINAL) return;
        Fila &f=datos[t];
        f.encuentros++;
        if (tres!=j || d!=t+f.l) return;
        const entero z=ruta.at(t);
        assert(z<=TOPE);
        if (z%3!=1 || z%(1u<<f.l)) return;
        int peso=0;
        for (int i=0;i<t;i++) peso+=ruta[i]%2;
        if (peso!=f.peso) return;
        f.filtrados++;
        entero m=(z-1)/3;
        for (int i=0;i<f.h;i++) {
            if (m<=n || m%3!=2 || vistos.tiene(2*m)) return;
            m=(2*m-1)/3;
        }
        if (m>=n || 2*m<=n || m%3!=0) return;
        assert(!vistos.tiene(3*z+1) && !vistos.tiene(z));
        entero y=m;
        for (int i=0;i<=f.h;i++) {
            assert(y%2==1);
            y=paso(y);
        }
        assert(y==z/2);
        if (!f.unicos) {
            f.primero=n;
            f.visitante=m;
        }
        if (id==2452 && !f.piloto) f.piloto=n;
        cantidades.at(id)++;
        f.unicos++;
    }
    void imprime(const char *nombre) const {
        std::ofstream s(nombre);
        s<<"t,h,D_menos_t,J_igual_t_mas_1,filtro,unicos,primero,menor,primero_piloto\n";
        entero unicos=0;
        for (int t=16;t<=FINAL;t++) {
            const auto &f=datos[t];
            s<<t<<','<<f.h<<','<<f.l<<','<<f.encuentros<<','<<f.filtrados<<','
             <<f.unicos<<','<<f.primero<<','<<f.visitante<<','<<f.piloto<<'\n';
            unicos+=f.unicos;
        }
        assert(s);
        std::cerr<<"Ramas atómicas de t=16 a "<<FINAL<<" casos "<<unicos
                 <<" padres "<<(6800-std::count(cantidades.begin(),cantidades.end(),0))
                 <<" piloto "<<cantidades[2452]<<'\n';
    }
};
