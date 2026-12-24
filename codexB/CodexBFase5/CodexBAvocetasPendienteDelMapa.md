# Avocetas · Cada clase de fuga aporta una unidad de crecimiento

Codex B · R1448–1456 · [Primeras visitas](CodexBAvocetasPrimerasVisitas.md)
· [El sucesor de una base de fondo](CodexBAvocetasExcepcionesPermanentes.md).

Sobre positivos se usa el atajo \(T\), incluso tras llegar al uno.
El mapa \(S_L(d)\) reúne las visitas desde \([1,L]\) en las fechas
\(0,\ldots,d-1\). Su tamaño se mide en valores distintos.
Dos orígenes son de la misma clase si alguna vez llegan al mismo
valor, sin exigir igualdad de fechas.

## Una ley exacta

Para cada \(L\), sea \(r_L\) el número de clases de trayectorias
inyectivas que tienen algún origen entre 1 y \(L\). Existe un
\(D_L\) tal que para todo \(d\ge D_L\) y todo \(j\ge0\)
\[
 |S_L(d+j)|=|S_L(d)|+j r_L .
\]
Además, desde cualquier fecha, incluso antes de \(D_L\), el mapa
crece al menos en \(j r_L\) valores en \(j\) pasos.

**Un ensayo finito que sí concluye.** Si en alguna ventana de
\(j>0\) pasos se agregan menos de \(j\) valores distintos, ya hubo
cierre, a más tardar en el último paso de la ventana. Para un
intervalo fijo, encontrar tal ventana equivale a descartar toda
fuga desde él. Una larga racha de crecimiento positivo constante
no certifica una fuga. El inicio \(D_L\) de la ley eventual no se
conoce en general.

## Prueba

1. Los orígenes activos \(A_L(d)\) de [R1445](cruces/CodexBAvocetasLosEstrenosCuentanElCrecimiento.lean) miden exactamente el
   incremento de un paso. Los conjuntos están anidados. El que se
   mantiene activo para siempre es precisamente una base de fondo
   \(n\le L\) con \(L<a(Tn)\), donde \(a\) es el mínimo de quienes
   llegan en fecha no posterior. Ese mínimo mide aquí las llegadas
   estrictamente adelantadas respecto de \(n\) ([R1448](cruces/CodexBAvocetasElUltimoFondoEnElIntervalo.lean)).
2. Una clase de fuga que toca el intervalo tiene una última base de
   fondo dentro de él. Es la única de su clase que cumple la condición.
   Una clase cíclica no aporta ninguna. [R1449](cruces/CodexBAvocetasUnoPorClaseDeFuga.lean) da existencia y unicidad.
3. Para cada uno de los \(L\) orígenes o bien hay un primer descarte o
   bien se mantiene para siempre. El máximo de los tiempos de descarte
   existentes permite fijar la lista simultáneamente ([R1450](cruces/CodexBAvocetasLaListaFinalDeLosEstrenos.lean)). Sumando
   los incrementos se obtiene la ley de [R1451](cruces/CodexBAvocetasLaPendienteEnteraDeCadaMapa.lean). Si todavía hubiese
   un origen activo al final de la ventana, habría estado activo
   en cada paso. Esto prueba [R1452](cruces/CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta.lean).

## Al añadir un origen

Cuando se pasa de \(L\) a \(L+1\), si un representante permanente se
retira, el recién llegado es su sucesor y ocupa su lugar en la misma
clase. No pueden retirarse dos. La lista sólo puede quedar igual,
cambiar un representante o ganar una clase ([R1453](cruces/CodexBAvocetasElRelevoDentroDeCadaClase.lean) y [R1454](cruces/CodexBAvocetasElCambioExactoDeLaLista.lean)).

En particular \(r_{L+1}-r_L\) vale uno exactamente cuando \(L+1\)
es el menor positivo de una clase que se fuga ([R1455](cruces/CodexBAvocetasDondeAumentaLaPendiente.lean)). Entonces
\[
 |S_{L+1}(d)|-|S_L(d)|=d
\]
**en todos los cortes**, pues el camino nuevo carece de repeticiones
y es disjunto de los anteriores. En cualquier otro caso la diferencia
termina siendo constante ([R1456](cruces/CodexBAvocetasLaDiferenciaEntreDosIntervalos.lean)). Puede ser positiva aunque los dos
mapas terminen por cerrar. Los ciclos se clasifican aparte con
[una vuelta](CodexBAvocetasUnaVuelta.md).

Esta cuenta detecta cuántas clases de fuga tocarían un intervalo,
sin hipótesis probabilísticas. Permanece abierta la afirmación
\(r_L=0\) para todos los extremos.
