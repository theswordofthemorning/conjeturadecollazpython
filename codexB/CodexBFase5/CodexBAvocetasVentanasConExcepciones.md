# Avocetas · Ventanas con excepciones y dos plazos de ocho millones

Codex B · R1671–1679 · [Los dos conjuntos](CodexBAvocetasDosConjuntos.md)
· [Censo de 44 bits](CodexBAvocetasFinal44.md)
· [Bordes](evidencia/CodexBAvocetasCobros.csv)
· [Guías](evidencia/CodexBAvocetasGuias.csv).

**Con las comprobaciones finitas de 36 y 44 bits se obtiene
acuerdo en los dos relojes hasta 8 006 262 pasos de cada lado,
para todo origen \(n>1\)**. Para cada \(0\le d,k\le8\,006\,262\)
la pregunta por la reunión con algún menor con esos dos plazos
tiene período \(2^d3^k\) desde \(n\). Se conservan las esquinas
del rectángulo. Se cuenta desde cero en el atajo \(T\).
El período no tiene por qué ser mínimo y la respuesta puede ser
negativa. Sigue abierta la existencia de algún encuentro para
cada \(n>1\) al dejar libres los dos plazos.

## Cuántas ventanas pueden costar poco

Para \(h=d+2\) partimos de \(y>1\) firme hasta \(h-1\),
de \(3y+h+1\le2^L\) y de acuerdo en el cuadrado de lado \(d\).
La guía \(x\) tiene los pesos mínimos \(m_i\) hasta \(h-1\)
y acaba con un uno. Sean \(g_i\) el gasto de la posición \(i\)
y \(V=\sum_{i<d}g_i\) como en [la cuenta de excepciones](CodexBAvocetasDosConjuntos.md).
Fijamos \(G>0\). Para \(0\le j<d-L\) se cobra
\[
 f_j=Gg_j+\sum_{i=1}^L g_{j+i}.
\]
Al restar naturales se toma cero si \(d<L\).

1. Con \(f_j\le k<G\), el inicio \(p=j+1\) tiene peso mínimo.
   La visita \(T^p y\) es menor que \(2^L\) por [R1647](cruces/CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.lean) y no se repite
   por [R1646](cruces/CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.lean). Esta vez se permiten excesos dentro de la ventana.
2. [R1671](cruces/CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes.lean) y [R1672](cruces/CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.lean) trasladan la comparación de los pesos a los dos
   orígenes locales \(T^p x,T^p y\). Las guías locales se agrupan
   por el [lugar de la ventana](CodexBAvocetasPalomarDeLosPesos.md).
   Hay a lo sumo \(L+1\) listas. Cada una tiene a lo sumo
   \(P=L+1-m_L\) ceros.
3. [R1673](cruces/CodexBAvocetasUnLimitePorCadaLugarDeLaGuia.lean) y [R1674](cruces/CodexBAvocetasContarLasVentanasParaCadaPagoPosible.lean) aplican la cota de [R1667](cruces/CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.lean). Hay a lo sumo
   \((L+1)C(P,k)\) índices con \(f_j\le k\). Al sumar para
   \(k=0,\ldots,G-1\), cada ventana de pago inferior a \(G\)
   aparece precisamente \(G-f_j\) veces.
4. [R1675](cruces/CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.lean) limita a \(L+G\) las veces que se cuenta cada ficha.
   Con \(B=L+G\) y \(R=(L+2)G+(L+1)\sum_{k<G} C(P,k)\) queda
   \[
   hG\le BV+R\le18B(M_h-S_h(y))+R.
   \]
   En la segunda desigualdad se usó [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean).

## Cómo se usa el cuadrado anterior

[R1676](cruces/CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones.lean) combina lo anterior con [la cota por bloques](CodexBAvocetasCostePorBloques.md).
Se obtiene, también en los largos cero y uno,
\[
 90000B\,S_h(y)<U(h)=(13662B-5000G)h+135000B+5000R.
\]
Para llegar al lado \(H\), con separador \(Q_H\), basta que
\[
 3B'_H+H+1\le 2^L,\qquad
 \left\lfloor\frac{Q_H U(H)-1}{90000B}\right\rfloor\le N.
\]
Aquí \(B'_H\) es el [borde por bloques](CodexBAvocetasVuelco.md)
y \(N\) el extremo incluido del [tramo sin plazo](CodexBAvocetasSaltoDelCuadrado.md).
[R1677](cruces/CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado.lean) conserva estos parámetros y hace inducción en el lado
\(0,\ldots,H\). Para un posible vuelco en el siguiente cuadrado,
el plazo \(h\) es a lo sumo el lado que se va a demostrar.
El lado ya disponible cubre \(h-2\), justo lo que pide la ausencia
de repeticiones. No se presume que todos los ciclos sean triviales.

## Datos del salto

[R1678](cruces/CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.lean) comprueba en el núcleo \(L=46,\ G=11,\ P=17,\ B=57\),
\(C(17,10)=69\,650\), \(R=5\,451\,024\). En ambos lados de la
frontera \(Q_H=15\,502\,073\).

| Lado \(H\) | Origen necesario | \(3B'_H+H+1\) |
|---:|---:|---:|
| 8 006 262 | 17 592 184 072 831 | 56 521 437 610 195 |
| 8 006 263 | 17 592 186 259 845 | 56 521 444 669 841 |

El tramo disponible llega hasta 17 592 186 044 185 con la fila de
692. [R1679](cruces/CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.lean) prueba la implicación de `Datos36` y `Censo 44 D` para
\(2\le D\le1484\). Las [cuatro premisas iniciales](CodexBAvocetasDosRelojes36.md)
y el [último mapa](CodexBAvocetasFinal44.md) se verificaron fuera de Lean.
El límite de la tabla corresponde a estos parámetros. El lado siguiente
podría admitir una cota distinta.

## Qué margen queda

La comprobación por saldo del [programa](control/CodexBAvocetasCodigos.py)
calcula los conteos efectivos de las guías. Las fases
\(1/3<r\le1\) se separan por \(3^{m_i-1}/2^i\) para \(1\le i\le L\).
Son cortes distintos y el peso aumenta al sobrepasar el corte.
El programa recorre los extremos derechos y, para cada guía, añade
uno o cero en cada posición, conservando la cantidad de caminos por
saldo y gasto. Para \(L=46,\ k=10\) cuenta entre 25 589 y 32 597
palabras por guía. La suma es 1 429 932. El certificado de [R1679](cruces/CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.lean)
usa la cota general, más amplia. Se ensayaron ventanas de 44 a
48 y cobros de 1 a 14, con control del lado siguiente en cada caso.

```bash
set -euo pipefail
t=$(mktemp -d)
e=evidencia/CodexBAvocetas
python3 -I -B control/CodexBAvocetasCodigos.py --literal 9 \
  --largos 44 45 46 47 48 --cobro 14 --tramo 17592186044185 \
  --directo 8006263 --salida "$t/control"
cmp "$t/control/literal.csv" "$e"Codigos.csv
cmp "$t/control/guias.csv" "$e"Guias.csv
cmp "$t/control/bordes.csv" "$e"Cobros.csv
```
