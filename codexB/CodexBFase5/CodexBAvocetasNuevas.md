# Avocetas · Qué hay que resolver al subir un piso

Codex B · R1182–1193 · [Una sola pareja](CodexBAvocetasUnaPareja.md) ·
[Los cuatro índices que se repiten](CodexBAvocetasImpares.md).

En altura \(m\) ponemos \(D=2^m\). Una columna \(1\le i<D\)
parte de \(i+Dp\), \(p=0,1,2,3\). El atajo \(T\) divide los pares
por dos, envía los impares a \((3x+1)/2\) y continúa en el ciclo
de 1 y 2. La **firma** es \((w,y)\) con \(w\) impares antes del
paso \(m\) e \(y=T^m i\). Dos números se reúnen si sus iteradas
coinciden en relojes independientes. Un plazo \(q\) admite las
fechas de 0 a \(q\) inclusive.

## Una lista sin preguntas repetidas

Al pasar del tablero completo de altura \(m-1\) al de altura \(m\)
se añaden sólo las siguientes preguntas.

1. Conservar las firmas que aparecen **por primera vez** en \(m\).
2. Eliminar una firma si **alguna** de sus columnas tiene
   \(T^k(3D+i)<D\) para algún \(k\le m\).
3. Por cada firma restante preguntar una sola vez si se reúnen
   \[
                         y+2\cdot3^w,\quad y+3\cdot3^w .
   \]

Se usa la primera altura de la **firma completa**, sin normalizar la
salida. No hace falta mirar un archivo de alturas anteriores.
En cada piso se recolectan las firmas de índices impares y se retiran
las que tengan algún índice par o alguna bajada, incluso si hay otras
copias que resisten. El índice auxiliar cero queda excluido. [R1192](cruces/CodexBAvocetasUnSoloBarridoParaLasFirmas.lean)
prueba esta segunda descripción.

**Equivalencia exacta.** En [R1187](cruces/CodexBAvocetasLaListaExactaDeSalidas.lean) se demuestra que el tablero binario
de [R653](cruces/CodexBAvocetasCobertura.lean) sin huecos pasa en la altura \(d+1\) a algún plazo si y sólo
si pasa en altura \(d\) a algún plazo y se resuelven las preguntas
nuevas del piso \(d+1\). La lista acumulada hasta \(d\) equivale al
tablero completo de altura \(d\). [R1190](cruces/CodexBAvocetasCuantasParejasHayEnLaLista.lean) demuestra que las incorporaciones
de alturas distintas son disjuntas.

Si la lista acumulada se resuelve hasta \(q\), **cada positivo menor
que \(2^{d+1}\) llega a 1** en una fecha \(j\) que satisface

\[
          2j\le162+\max(d-7,0)(32q+17(d+8)).
\]

Los relojes \(q\) se cuentan desde las dos salidas que se consultan.
[R1193](cruces/CodexBAvocetasLaPruebaFinitaDeLaLista.lean) proporciona el algoritmo finito `comprueba d q` y sus dos
implicaciones. Siguen faltando plazos de éxito para alturas sin cota.

## Por qué basta con las preguntas nuevas

Para una firma se tiene \(T^m(i+Dp)=y+3^wp\). Al añadir ceros
al comienzo de la palabra se conserva la firma en alturas mayores.
Toda aparición en índice par se reduce al piso anterior dividiendo
entre dos. Por eso en la primera altura positiva de una firma de
peso positivo todos sus índices son impares. [R1183](cruces/CodexBAvocetasLasFirmasNuevasQueResisten.lean) usa la primera
aparición de [R1046](cruces/CodexBAvocetasLaAlturaDeUnSoloRepresentante.lean).

Hasta \(m\), la rama 2 siempre es menor que la 3 en el mismo reloj.
La diferencia en fecha \(k\) es \(2^{m-k}3^{w_k(i)}\).
Si la rama 3 baja de \(D\), ambas están debajo. Además, para resistir
debe cumplirse \(2^k<4\cdot3^{w_k(i)}\) en cada prefijo, incluido
el último. Se usa \(i+3D<4D\) y el control entero de [R1182](cruces/CodexBAvocetasLaUltimaRamaNoPuedeBajar.lean).

Supongamos que todos los positivos bajo \(2^d\) están en el ciclo
a tiempo \(t\). Sea \((w,y)\) una firma de altura \(d\), nacida en
\(m\le d\). Hay dos posibilidades.

* Su pregunta forma parte de la lista. Las dos ramas altas de la
  columna actual se reúnen hasta \(q+d\).
* Se retiró por una bajada. En la primera altura, las dos ramas
  de alguna copia habían pasado por debajo de \(2^m\le2^d\).
  Al llegar al corte, sus salidas están a lo sumo a \(t\) pasos del
  ciclo. Por igualdad de firma, las dos ramas altas de la columna
  actual están en el ciclo a tiempo \(t+d\).

En ambos casos se obtiene la regla de [R1184](cruces/CodexBAvocetasReunionOEntradaEnElCiclo.lean) y [R1185](cruces/CodexBAvocetasUnaSolaBajadaLiberaLaFirma.lean). Esta disyunción
se conserva al avanzar todas las entradas a la vez. Sirven entonces
las [dieciséis rondas](CodexBAvocetasUnaPareja.md) empezando en
\(t+d\). El tiempo para duplicar el intervalo es a lo sumo
\(t+d+16(q+d)\). [R1186](cruces/CodexBAvocetasElPlazoDeLaListaDeFirmas.lean) suma los costes desde la base de los 255
primeros positivos, en el ciclo al tiempo 80. El paso adicional
garantiza la llegada a 1.

Recíprocamente, del tablero completo se recuperan todas las parejas
altas por [R1172](cruces/CodexBAvocetasUnSoloRepartoEnLaMismaAltura.lean). Para cada firma que se pregunta, se eleva un índice
hasta \(d\) y se avanza la cita al corte. Los mismos relojes sirven
desde la salida.

## Cuánto puede crecer la lista

Si \(N_d\) cuenta las preguntas **acumuladas**, [R1191](cruces/CodexBAvocetasDiecinueveVeinteavos.lean) prueba sin
hipótesis externas

\[
                   N_d^{20}\le 3^{20}2^{19d}.
\]

Así, la fracción respecto de \(2^d\) es a lo sumo \(3/2^{d/20}\).
La lista sigue pudiendo crecer. Construirla por barrido recorre más
columnas que las preguntas de reunión que conserva.

La cuenta usa dos enteros que permiten evitar logaritmos y raíces.
Sean \(A=362,\ B=209,\ C=A+B=571,\ F=2B^2\).
A cada índice de peso \(w\) en altura \(m\) se le da el valor
\(V=A^w B^{m-w}\). Los dos levantamientos al agregar un bit dan
pesos \(w\) y \(w+1\) en algún orden. En [R1188](cruces/CodexBAvocetasLaSumaSegunElPesoBinario.lean) la suma sobre los
índices impares de altura \(m+1\) es \(AC^m\).

Para un candidato impar de altura \(m\), se tiene
\(2^m<4\cdot3^w\). Como \(A^2\ge3B^2\), se deduce \(F^m\le4V^2\).
Sea \(K_m\) el número de esos candidatos, contando incluso los que
se eliminarán. [R1189](cruces/CodexBAvocetasElPesoDeUnaFirmaDificil.lean) da \(K_{m+1}^2F^{m+1}\le4A^2 C^{2m}\).
Por \((a+b)^2\le 2a^2+2b^2\) y \(18F+8A^2\le9C^2\), la suma
\(S_d=\sum_{m=0}^d K_m\) verifica \(S_d^2 F^d\le9 C^{2d}\).
Se usa \(N_d\le S_d\) y \(C^{20}\le 2^{19}F^{10}\). El núcleo
verifica las constantes exactas.

**Alcance.** Prueba en Lean y [recibo](evidencia/CodexBCrucesFase5.txt)
con 58 consultas nuevas. El conteo es determinista sobre columnas
y firmas. No se usa una ley probabilística de las órbitas.

## Medición posterior · La lista completa hasta el piso 32

El [programa por sufijos](control/CodexBAvocetasLista.cpp) produjo
la [tabla por peso](evidencia/CodexBAvocetasListaPesos.csv) y el
[control independiente](control/CodexBAvocetasLista.py) la redujo
al [resumen por piso](evidencia/CodexBAvocetasLista.csv).

En el piso 32 se parte de 4 294 967 295 columnas positivas. Quedan
125 729 022 firmas nuevas después de los descartes de R1193,
representadas por 127 018 071 columnas. La lista acumulada hasta ese
piso suma 273 376 543 preguntas. Se midieron los dos relojes desde
las **salidas** del corte, sin contar los pasos previos. El mayor
plazo mínimo fue 717. Para \(w=24\), \(y=31\,977\,753\,398\),
las salidas son 596 836 826 360 y 879 266 362 841. Se ven por
primera vez con plazo común 717 en el valor 20, con fechas 157 y
717 respectivamente. Se cotejó la intersección directa de los
conjuntos de visitas también en 716, donde es vacía.

Para reproducir la lista se leen palabras de paridad desde el final.
En un sufijo de \(t\) pasos y \(k\) impares se tiene
\(2^tY=3^k X+c\). Al anteponer el bit \(\epsilon\) la constante pasa
a \(2c+\epsilon 3^k\). Que la visita \(X\) de la copia alta no baje
de \(2^d\) equivale a
\[
 Y\ge 3^k2^{d-t}+\lceil c/2^t\rceil .
\]
Se toma el máximo de los umbrales, incluida la salida. Para la firma
de la columna original, \(y\) es el representante de \(c/2^t\)
módulo \(3^w\) al terminar la palabra. Cada bit impar añade
\(3^k/2^{t+1}\) en ese módulo. Tras \(r\) impares los \(r\) tritos
bajos ya están fijados. Así se trabaja por grupos sin separar copias
de una firma. Se retira todo el grupo de una firma si hay un índice
par o si \(Y=y+3\cdot3^w\) queda bajo algún umbral de sus copias.
Los pesos con \(4\cdot3^w\le2^d\) se omiten porque ya falla la salida.

Es un cálculo finito exterior a Lean. Se cotejaron directamente
todas las columnas hasta el piso 18, incluidas 45 228 preguntas y
sus plazos, con tres particiones. Para el resto se comprobaron los
recuentos y los testigos de los extremos por peso. No se repitió la
enumeración completa de 32 bits por otro algoritmo.

Para recalcular desde el directorio de la fase, las tres primeras
órdenes tras compilar permiten verificar el contraste pequeño y el
resumen con los archivos guardados. Las dos últimas reproducen el
barrido grande.

```sh
zona=$(mktemp -d)
f=control/CodexBAvocetasLista
g++ -O3 -std=c++17 -fopenmp "$f.cpp" -o "$zona/lista"
python3 -I -B "$f.py" --ejecutable "$zona/lista" --hasta 18
python3 -I -B "$f.py" --tabla evidencia/CodexBAvocetasListaPesos.csv \
    --hasta 32 --salida "$zona/resumen"
cmp "$zona/resumen" evidencia/CodexBAvocetasLista.csv
"$zona/lista" 1 32 2 0 0 > "$zona/tabla"
cmp "$zona/tabla" evidencia/CodexBAvocetasListaPesos.csv
```
