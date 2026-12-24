# Avocetas · Pendientes para cualquier rectángulo de plazos

Codex B · R1590–1597 · [Los dos relojes](CodexBAvocetasDosPlazos.md)
· [Cocientes exactos](CodexBAvocetasDosFracciones.md).

Sobre los naturales usamos el atajo \(T\). En la llegada de \(z\)
a \(T^j z\), sea \(w_j(z)\) la cantidad de pasos impares antes de
\(j\), y \(\lambda_j(z)=3^{w_j(z)}/2^j\) su pendiente. Tomamos
fechas desde cero. En cada rectángulo \(0\le d\le D,\,0\le k\le K\)
se comparan las respuestas a dos preguntas.

* **Encuentro real.** ¿Algún \(x<n\) cumple \(T^k x=T^d n\)?
* **Ventaja por pendiente.** ¿Algún \(x\), de cualquier tamaño, llega
  al mismo destino con \(\lambda_k(x)>\lambda_d(n)\), o con la misma
  pendiente y \(x<n\)?

Las llamamos `Dentro` y `Gana`. El **acuerdo** en un cuadro pide
que las respuestas coincidan en cada subrectángulo con vértice
inferior \((0,0)\). No obliga a que coincidan las llegadas en
tiempos exactos, ni todos los testigos.

## Un borde pequeño y un período

Sean \(q_H,t_H\) los dos [cocientes](CodexBAvocetasDosFracciones.md)
de [R1414](cruces/CodexBAvocetasLosDosBordesEnUnaSolaLectura.lean). Para \(D,K\le H\) ponemos
\[
 Q_H=\max(q_H,t_H),\qquad B_H=\lfloor Q_H H/3\rfloor,
 \qquad P_{D,K}=2^D3^K .
\]

1. Para todo \(n>B_H\) hay acuerdo en el cuadro de lado \(H\).
2. Para cualquier \(n\), la segunda pregunta tiene período
   \(P_{D,K}\), simultáneamente en todos los subrectángulos.
3. Por tanto, desde \(n>B_H\), las preguntas reales y cada esquina
   en el rectángulo se conservan al trasladar por cualquier múltiplo
   de \(P_{D,K}\).

El borde es incondicional. Con la [cota de Rhin](CodexBAvocetasRhin.md)
como hipótesis externa se obtiene \(3B_H\le H^{15}\). En la
[comparación de un solo reloj](CodexBAvocetasPeriodoDelSocio.md)
se usa otro borde, algo menor.

## Qué ocurre si la llegada viene de arriba

La construcción de los cocientes por ambos lados da para cualesquiera
dos pendientes \(\lambda<\mu\) de longitudes hasta \(H\)
\[
 (Q_H+1)\lambda\le Q_H\mu .
\]
Se usa el cociente de una u otra orientación según cuál sea el
reloj mayor ([R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean)).

Supongamos \(a\le n\le b\), \(T^d a=T^k b\) y firmes los prefijos
de \(a\) anteriores a \(d\). Esto significa
\(\lambda_j(a)\ge1\) para \(j<d\). Por el [coste de un tercio](CodexBAvocetasFranja.md),
\[
 3n\lambda_k(b)\le3T^k b=3T^d a
       \le(3n+w_d(a))\lambda_d(a).
\]
Si el de arriba tuviera mayor pendiente, cancelar daría
\(3n\le Q_H w_d(a)\le Q_H H\), imposible encima del borde.
Esto vale también tomando \(k=0\) y \(b=T^d a\) ([R1591](cruces/CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.lean)).

Por inducción, si \(a\le n\) y todos los valores estrictamente
intermedios están en \(n\) o más arriba, sus prefijos anteriores
son firmes. En el primer fallo de firmeza se podría aplicar
justamente el caso \(k=0\) de la desigualdad anterior ([R1592](cruces/CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.lean)).

* Si falta encuentro real, el origen no ha caído por debajo de
  sí mismo y tiene prefijos firmes. Ninguna llegada desde arriba
  puede mejorar su pendiente. La igualdad con socio menor también
  queda descartada.
* Si existe encuentro real, se elige una esquina. En el camino
  del socio \(x<n\), toda fecha estrictamente intermedia tiene
  valor al menos \(n\). Si tuviera un valor menor, éste mismo sería
  un socio con menos pasos. Por tanto el socio tiene prefijos
  firmes y su pendiente es al menos la del origen. El empate es
  favorable por \(x<n\).

Ésta es la equivalencia de [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean).

## Trasladar y deshacer el traslado

Supongamos \(n'=n+2^d t\) con \(3^k\mid 3^{w_d(n)}t\). El destino
se desplaza en \(3^{w_d(n)}t\). Para un socio de peso \(u\le k\)
en \(k\) pasos, escribamos esa cantidad como \(3^u c\). Trasladar
al socio en \(2^k c\) produce exactamente la nueva llegada con
el mismo peso.

La vuelta siempre existe. Si el nuevo socio \(x'\) fuese menor
que \(2^k c\), [R1537](cruces/CodexBAvocetasElResiduoDeLaImagenSigueDebajo.lean) daría \(T^k x'<3^u c\), insuficiente incluso
para cubrir el desplazamiento. Al deshacer se conservan ambos
pesos. En caso de empate de pendientes los dos desplazamientos
son iguales, de modo que el orden de orígenes se conserva también
([R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean) y [R1595](cruces/CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.lean)).

La condición sobre \(t\) se cumple al sumar \(P_{D,K}\) para todos
los pares del rectángulo. Una esquina se reconoce porque su
rectángulo responde afirmativamente y todos los estrictamente
menores contenidos en él responden negativamente. Así se obtiene
el período de [R1596](cruces/CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.lean) y [R1597](cruces/CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.lean). El período mostrado puede no ser mínimo.
