# Avocetas · Las tablas también se repiten en bloques

Codex B · R1788–1792 · [Tablas de finales](CodexBAvocetasTablasDeFinales.md)
· [Margen fijo por presupuesto](CodexBAvocetasMargenDeLosFinales.md).

Se considera una sucesión \(g(i)\) con una lectura
\(g(r+B)=f(R_r)\), donde \(R_r=2^r/3^{m_r}\). La función \(f\)
es constante en cada intervalo de la partición de \((1/3,1]\)
por un conjunto finito \(F\) de cortes racionales. Se incluye el
extremo derecho. La letra \(g(i)\) puede ser una tabla entera.

* Para cualquier \(H\ge1\), a partir de \(B\) hay como mucho
  \(H(|F|+1)+1\) bloques de \(H\) letras consecutivas.
  **Cada bloque que aparece vuelve con espera acotada.**
* Dada una condición decidible sobre las letras, se puede
  averiguar si hay un plazo que garantice un acierto en cada
  ventana, y calcular el menor si lo hay. Cuando un plazo
  falla, las ventanas fallidas también se repiten.
* Se pueden leer conjuntamente varias tablas en la misma
  posición. Por ejemplo, se elige \(B\ge18\max \omega-2\)
  para varios presupuestos y finales de varios largos.

## Algoritmo y prueba

En la fase \(\theta\) el valor de la fase \(j\) posiciones
después es \(\theta R_j\) si este producto es mayor que \(1/3\)
y \(3\theta R_j\) en otro caso. [R1788](cruces/CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior.lean) lleva los cortes a la
posición inicial. Se añade \(1/(3R_j)\) y por cada \(u\in F\)
se añade \(u/(3R_j)\) si \(R_j\le u\) o \(u/R_j\) en caso contrario.
Los cortes fuera del intervalo no aportan letras.

[R1789](cruces/CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes.lean) toma la unión para \(0\le j<H\). Se leen los bloques en
los extremos derechos de la nueva partición, incluyendo uno.
[R1790](cruces/CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.lean) prueba que esta lista es exacta, pues toda celda tiene
largo positivo y el regreso de [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) le da una espera finita.

[R1791](cruces/CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.lean) acota el número de bloques y prueba el criterio de
cobertura. Para decidir la existencia de plazo basta que alguna
letra satisfaga la condición. Si existe, se aumenta \(H\) desde
uno hasta que cada bloque de la lista contenga un acierto.
La comprobación de \(H-1\) certifica la minimalidad. [R1792](cruces/CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones.lean)
aplica el procedimiento a las tablas completas con el margen
de [R1784](cruces/CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.lean) y a los productos de lecturas.

Aquí una ventana recorre **largos de comienzo** sucesivos y el
final se fija por paridades. La ventana de [R653](CodexBAvocetasParidad.md)
recorre columnas a una misma altura y exige igualdad de valores
visitados por las parejas. Queda por establecer un paso entre
esas condiciones.
