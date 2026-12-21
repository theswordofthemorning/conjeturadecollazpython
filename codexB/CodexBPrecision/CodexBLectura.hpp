// Codex B. Inyecta las consultas largas al pasar por cada fecha.
#pragma once
#include <cassert>
#include <iostream>
#include <fstream>
#include <array>
#include <vector>
#include <string>

class Consultas {
    std::vector<std::array<int,3>> abajo[390];
public:
    void abrir(const char *ruta) {
        std::ifstream f(ruta);
        int j,w,z,a,anterior=389;
        while(f>>j>>w>>z>>a) {
            assert(68<j&&j<=anterior&&4961*j<7863*w&&w<=j&&w<=258);
            anterior=j;
            abajo[j].push_back({w,z,a});
        }
        assert(f.eof());
    }
    template<class F> void escribir(int j,F evalua) {
        for(auto [w,z,a]:abajo[j]) {
            auto n=evalua(j,w,z,a);
            std::cout<<j<<' '<<w<<' '<<z<<' '<<a<<' '<<n<<'\n';
        }
        assert(std::cout);
    }
};
