# Ratón y Leonas · Leer la clase de un origen con búsqueda finita

[Ley de los mínimos](LEY.md) · [Casillas](SUBFAMILIAS.md) · [Verificador](lean/Lector.lean) · [Control de muestras](evidencia/lector.csv)

Para cada \(x>0\) se genera la lista explícita de candidatos \(S_{d(x)}\) de [Celdas](lean/Celdas.lean), incluido el 1. Se aceptan los \(y>0\) de la lista con

\[
    C^i x = C^j y,\qquad 0\le i\le a(x),\quad 0\le j\le b(x).
\]

\(C\) es el mapa clásico, con el impar seguido de \(3x+1\). Continúa tras 1. La respuesta \(f(x)\) es el menor \(y\) aceptado o 0 si no se ve ninguno. La fecha de \(x\) y la del socio son independientes. Los tres parámetros son funciones de naturales a naturales. El mínimo verdadero \(m(x)\) de la clase se toma entre **todos** los positivos, con fechas libres. En las progresiones que incluyen 0 la condición de acierto excluye ese origen.

## Un cambio de comportamiento

Sea \(\nu=\ln(4/3)/3\), de modo que \(1/\nu\) es aproximadamente 10,42817849. Fijar una progresión \(ui+r,\ u>0,\ r\ge0\). Tomar la densidad natural en \(i=0,\ldots,N-1\), \(N\to\infty\). La misma conclusión vale para todas estas progresiones.

* Si \(b(x),d(x)\to\infty\), por despacio que sea, y para algún \(\varepsilon>0\) fijo se tiene \(\nu a(x)\ge(1+\varepsilon)\ln x\) a partir de algún \(x\), entonces \(f(x)=m(x)\) con densidad uno. Los parámetros pueden oscilar. [PorEncima](lean/PorEncima.lean).
* Si para algún \(\varepsilon>0\) fijo se cumple \(\nu a(x)+(20+d(x)+2b(x))\ln2\le(1-\varepsilon)\ln x\) a partir de algún \(x\), entonces \(f(x)=0\) con densidad uno. [PorDebajo](lean/PorDebajo.lean).

Para verlo con operaciones enteras, tomar \(\ell=\lfloor\log_2 x\rfloor\) y \(b=d=\lfloor\log_2\ell\rfloor\), dando 0 si el argumento es 0. [Relojes](lean/Relojes.lean) prueba el primer caso para \(\lceil 72283(\ell+1)/10000\rceil\) y el segundo para \(\lfloor72282\ell/10000\rfloor\). Así se sitúa el cambio cerca de 7,22826252 pasos clásicos por bit cuando \(b,d\) crecen de forma sublogarítmica. El caso de igualdad crítica queda fuera.

## Cómo se demuestra

Se usa el mecanismo de [Rahil Banthia](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Paths) que sustenta `fast_minimum`. Las unidades son las del mapa clásico. Se emplean `Power.by_landing` y `Power.radius_small`. Para que una propiedad tenga densidad uno entre los naturales basta probar lo siguiente para todo \(k\) suficientemente grande y después todo \(x\) suficientemente grande según \(k\). Se concede algún \(t\) con \(0<C^t x<2^{312k}\),

\[
   |\nu t-\ln x|\le R,\qquad
   |\ln(C^i x)+\nu i-\ln x|\le R\quad(0\le i\le t).
\]

Se puede tomar \(R\le(\varepsilon/2)\ln x\). La justificación es la estimación finita del conjunto que no ofrece esas condiciones con el radio original. La fracción excepcional es a lo sumo \(2^{40-k}\), y el radio para ese \(k\) tiene la forma \(64\ln x/\lfloor\sqrt{2^k}\rfloor+2^{23} 2^{2k}\).

**Por encima.** Fijado \(B=2^{312k}\), cada \(0<z<B\) se reúne con su mínimo y por finitud existe una cota común \(L(B)\) para ambas fechas. Esta cota puede ser desconocida. Para \(x\) suficientemente grande se tiene \(d(x)\ge B,\ b(x)\ge L(B)\) y \(\nu L(B)\le(\varepsilon/2)\ln x\). Quedan al menos \(L(B)\) pasos después de \(t\). Al tomar \(z=C^t x\), su mínimo \(m\le z<B\) está entre los candidatos, pues la lista contiene todos los mínimos menores que \(2^{19+d(x)}\). Prolongando los relojes se acepta \(m\). Todo aceptado es de la misma clase, así que la respuesta es exactamente \(m\). La encuesta sólo usa los relojes elegidos. La prueba de convergencia usa \(L(B)\) y no da una longitud de muestra suficiente.

**Por debajo.** Toda la lista está bajo \(2^{20+d(x)}\). Cada paso clásico en positivos multiplica por a lo sumo 4. Así los sitios visibles desde los socios están estrictamente bajo \(2^{20+d(x)+2b(x)}\). La cota sobre \(t\) obliga a \(t\ge a(x)\). En el tramo hasta \(a(x)\) el perfil logarítmico del origen lo mantiene por encima de ese techo. No se acepta ningún candidato.

**Traslado a las progresiones.** Si el conjunto excepcional tiene densidad cero, en una progresión hay a lo sumo tantas excepciones en \(N\) consultas como en \([0,(u+r)N)\) para \(N>0\), por inyectividad. [Transportar](lean/Transportar.lean) acota la diferencia de dos proporciones de etiquetas por la proporción de errores. Los dos casos pasan así a toda progresión fija sin restricción \(r<u\).

## Un límite para decidir cada padre

En el primer caso, [LeeLey](lean/LeeLey.lean) y [TodasLasMarcas](lean/TodasLasMarcas.lean) dan convergencia en variación total a la ley \(\mu\) del mínimo real,

\[
 \forall\eta>0\ \exists N_0\ \forall N\ge N_0\ \forall F\subseteq\mathbb N,\quad
 \left|\frac{\#\{i<N:f(ui+r)\in F\}}{N}-\mu(F)\right|<\eta.
\]

El conjunto \(F\) puede depender de la muestra. Para una prueba uniforme se elige \(H\) con \(\mu([H,\infty))<\eta/4\). Se toma el máximo de las longitudes requeridas para la cola y para los finitos subconjuntos de \([0,H)\) a precisión \(\eta/4\). La cola empírica pesa menos de \(\eta/2\), lo que permite volver a cualquier \(F\).

En particular, el padre \(s\) se retira si y sólo si la frecuencia de \(f(ui+r)\bmod589824=s\) tiende a cero. La llegada universal a 1 equivale a frecuencia límite uno de la respuesta 1. Basta **una** progresión fija, por ejemplo la del piloto, para medir todos los padres. La clase de reunión del consultado determina qué padre recibe el voto. En [G59](../victus3_20261218/MASA_G59.md) los votos se daban en componentes de listas de largo fijo y aparecía el factor \(\kappa\). Aquí la longitud de las trayectorias va creciendo y se recupera toda la masa.

## Un control que muestra la dificultad de estimar el límite

[lectura.py](control/lectura.py) comprueba el método en los 870400 valores \(r+589824t\) con \(r\) en los 6800 y \(0\le t<128\). [Desde128](lean/Desde128.lean) garantiza que el verdadero mínimo de todos es 1. El programa reconstruye la condición del signo desde la última paridad en sentido inverso y tabula el menor candidato por sitio. Para cada origen usa los dos calendarios enteros.

| Reloj | Vacía | Devuelve 1 | Otro candidato |
| --- | ---: | ---: | ---: |
| Breve | 233485 | 239791 | 397124 |
| Largo | 197607 | 276781 | 396012 |

La respuesta cambia en 59609 casos. La primera fila del [control](evidencia/lector.csv) toma aparte el intervalo de 1 a 65536. La elevada cantidad de respuestas provisionales distintas de 1 en una zona certificada ilustra por qué el límite requiere demostración. Estas frecuencias finitas no estiman la masa verdadera de una excepción.
