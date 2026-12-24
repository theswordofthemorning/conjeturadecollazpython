# Avocetas · Seis últimos largos verificados en el núcleo de Lean

Codex B · R1750–1759 · [Límite general y control independiente](CodexBAvocetasTechoDeLaFranja.md)
· [Tabla de 29 tamaños](evidencia/CodexBAvocetasUltimasClases.csv).

Para cada largo \(h=d+2\) del atajo se pide un origen
\(1<y\le2^D\) con \(2^j\le3^{w_j(y)}\) para **todo** \(j<h\).
Sea \(\Delta=M_h-S_h(y)\) la distancia en unidades del origen al
[máximo sin restricción de tamaño](CodexBAvocetasCosteExtremo.md).
Se acepta la igualdad en los cortes por novenos y se excluye en el octavo.

| Orígenes | \(\Delta\le 1/9\) | \(\Delta<1/8\) | \(\Delta\le 2/9\) | Prueba |
|---|---:|---:|---:|---|
| \(2,\dots,2^{44}\) | 47 | 48 | 51 | [R1758](cruces/CodexBAvocetasLosTresUltimosLargosA44Bits.lean) |
| \(2,\dots,2^{256}\) | 258 | 261 | 264 | [R1759](cruces/CodexBAvocetasLosTresUltimosLargosA256Bits.lean) |

Cada cifra asegura que existe un testigo en ese largo y se
excluyen todos los largos mayores. Las seis pruebas se reducen
en el núcleo con `decide +kernel`. No requieren los censos, la
tabla en Python, ni una conjetura sobre los ciclos positivos.
El resultado tampoco fija la última fecha de reunión entre dos
órbitas.

## Cómo se descartan infinitos largos a la vez

Sea \(K=1,2,3\), respectivamente. El [gasto](CodexBAvocetasDosConjuntos.md)
\(V_d\) no puede superar \(K\) por [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean), incluso para las dos
franjas cerradas. Y \(V_j\) no decrece al crecer \(j\).

A profundidad \(j\) se conserva el resto \(r=y\bmod 2^j\), la
visita \(T^j r\), las potencias \(2^j,3^{m_j},3^{w_j(y)}\)
y el gasto hasta entonces. Para el bit siguiente se ensayan
\(r\) y \(r+2^j\). En el segundo caso se añade \(3^{w_j(y)}\)
a la visita antes de aplicar \(T\). Se eliminan las ramas con
resto mayor que \(2^D\), peso inferior al mínimo o gasto excesivo.
[R1750](cruces/CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras.lean), [R1751](cruces/CodexBAvocetasElBitSiguienteDeCadaRepresentante.lean) y [R1752](cruces/CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado.lean) justifican el paso. Para \(D<H\le d\),
[R1753](cruces/CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.lean) y [R1754](cruces/CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.lean) garantizan que el origen está en la lista a profundidad
\(H\), pues \(y\bmod 2^H=y\).

* Para 44 bits la lista de gasto a lo sumo tres está vacía a
  profundidad 53. Para 256 bits lo está a profundidad 265.
  Ese mismo tope descarta los tres casos de cada fila.
* Si se propone un último largo \(h_*\), se toma \(H=h_*-1\).
  Sólo hay que someter los orígenes de esa lista a los ensayos
  con \(H\le d\) por debajo de la profundidad de la lista vacía.
  Por ejemplo, para \(h_*=51\) la lista a profundidad 50 contiene
  \(11\,380\,345\,428\,987\) y \(1\,485\,685\,283\,835\).
  Se prueban \(d=50,51,52\), que son los largos 52, 53 y 54.
* [R1755](cruces/CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo.lean) y [R1756](cruces/CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia.lean) calculan el máximo desde la guía y el sumando real
  por la visita. [R1757](cruces/CodexBAvocetasUnaPruebaFinitaDelUltimoLargo.lean) prueba que esos rechazos, un testigo y la
  lista vacía bastan para certificar un último largo.

Los 27 tamaños restantes de la tabla se verifican por dos
enumeraciones en Python y la cota general de [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean). Las columnas
de cantidades y de mínimos son asimismo cálculos independientes
de las seis pruebas de existencia y exclusión.
