# Avocetas · La respuesta exacta requiere memoria sin cota

Codex B · R1501–1506 · [Huecos aritméticos](CodexBAvocetasHuecosSinPlazo.md)
· [Proporción garantizada](CodexBAvocetasGanadoresSinPlazo.md).

Fijemos una base entera \(b\ge2\). Para cualquier predicado \(F\)
sobre los naturales consideramos todas las preguntas que quedan
después de fijar las cifras bajas
\[
                 q\longmapsto F(b^k q+r),\quad 0\le r<b^k .
\]
El conjunto de estas funciones se llama núcleo en base \(b\).
Dos funciones son distintas si alguna parte alta da respuestas
distintas. Se admite \(k=0\).

Para toda fecha \(d\ge1\), el predicado \(G_d(n)\) de los ganadores
sin plazo tiene núcleo infinito en **todas** las bases. El valor en
cero se puede elegir a voluntad.

## Lema para cualquier conjunto con huecos

Supongamos que en toda progresión \(Aq+B\) con \(A>0\) hay una
subprogresión cuyos elementos no satisfacen \(F\). Si el núcleo de
\(F\) es finito, existe una potencia \(D=b^m>1\) tal que para todo
\(j\ge0\)
\[
                 \#\{0\le n<D^j:F(n)\}\le(D-1)^j.
\]

1. Cada pregunta residual tiene la misma propiedad, por composición.
   Con un número finito de preguntas se puede refinar sucesivamente
   la progresión hasta encontrar una \(Au+B\) que todas rechazan.
   Por tanto ningún número de esa progresión puede ser parte alta
   de un entero aceptado ([R1501](cruces/CodexBAvocetasHuecosDeUnaFamiliaFinita.lean) y [R1502](cruces/CodexBAvocetasLosRestosDeUnLectorFinito.lean)).
2. Tomamos \(D>A+B\). Al añadir \(m\) cifras por la derecha a una
   parte alta \(x\), al menos uno de \(Dx,\ldots,Dx+D-1\) cae en
   \(Au+B\). Quedan a lo sumo \(D-1\) partes altas posibles por
   padre ([R1503](cruces/CodexBAvocetasUnBloqueProhibidoPorPrefijo.lean)). Cada parte alta posible desciende de otra posible,
   por división entre \(D\).
3. La inducción desde la parte alta cero da la cota ([R1504](cruces/CodexBAvocetasLaCuentaDeTodosLosPrefijos.lean) y [R1505](cruces/CodexBAvocetasLaCotaDelLectorConHuecos.lean)).
   Para un extremo arbitrario \(D^{j-1}<N\le D^j\), la proporción
   queda acotada por \(D(1-1/D)^j\). Por tanto tiende a cero.

Todo subconjunto de \(G_d\) hereda los huecos. Por eso **cualquier
regla con núcleo finito que sólo apruebe ganadores verdaderos cubre
densidad cero**. A la vez, [R1494](cruces/CodexBAvocetasElCosteDeRetirarElPlazo.lean) da densidad inferior positiva para
todos los ganadores. [R1506](cruces/CodexBAvocetasNingunNucleoFinito.lean) llega a la contradicción por desigualdades
enteras, sin necesitar la existencia de ningún límite.

El resultado se refiere al reconocimiento exacto de todos los
orígenes a una fecha. El primer ganador se sigue pudiendo
[calcular finitamente](CodexBAvocetasLosDosPrimeros.md).
