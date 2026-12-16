# Ratón, Leonas, Cigarras y Vicuñas · El valor que falta al salir

16 de diciembre de 2026 · C70, B61 y A60 · [Flechas](GRAFO_TERMINALES.md) · [Ventana alta](VENTANA_RED.md) · [Medición](CONTROL_SUMIDEROS.md) · [Evidencia](evidencia_sumideros.txt)

## Reducción de un paso

Usamos T(a)=a/2 para a par y (3a+1)/2 para a impar positivo, continuando después de 1. S(a) son los terminales de todas las bajadas desde a. En la [red](GRAFO_TERMINALES.md) se toman ambos lados de 0≤l<L con fechas 0…H. Para un lado x de índice k<L, una etiqueta está dentro si se conecta a x. Un valor a está dentro si todas las etiquetas de S(a) están dentro. Una salida es un paso desde un valor dentro a otro que no está dentro.

Toda salida exige novedad, es decir, S(T(a)) contiene alguna etiqueta que falta en S(a). Para una novedad se obtiene un único n por la [criba de fechas](TERMINALES_HUELLA.md#cuándo-un-paso-aporta-algo).

- Si a=16n+11 o a=32n+23, devolver n.
- Si a=16j+3, sustituir a por 6j+1 y repetir.

La sustitución disminuye a. Las clases son disjuntas. Fuera de estas ramas no puede haber novedad. Con bₙ=16n+11, cₙ=24n+17, wₙ=18n+13 y sₙ el único terminal de bₙ, se tiene

    sₙ ∈ S(a),    S(T(a)) = S(a) ∪ S(wₙ).

Para bₙ se abren las dos ramas de cₙ. En 32n+23 se baja por V a bₙ. Su imagen 48n+35 baja por R al origen y por V a cₙ. En 16j+3 se utiliza S(T(a))=S(a)∪S(T(6j+1)) y S(6j+1)⊆S(a). [SalidaTerminal.forma](SalidaTerminal.lean) prueba la identidad para toda reducción, sin requerir la recíproca de la criba de novedad.

## Lo que vale sin hipótesis de llegada

Si a está dentro, sₙ también lo está. Si cₙ fuera usado por alguna bajada de la red, ese lado aportaría sₙ y toda S(wₙ), de modo que T(a) seguiría dentro. Por tanto, en una salida falta cₙ entre los valores usados y sₙ es un sumidero. Por la [unicidad](GRAFO_TERMINALES.md#unicidad-del-sumidero), **todas las salidas de todos los lados de una misma componente tienen el mismo índice n**. Puede haber fechas distintas o no haber salida.

Si x carece de camino hacia un índice menor que k y 2Tʲ(x)+1<9k+2, la [ventana alta](VENTANA_RED.md#prueba) asegura una primera salida en una fecha i con H<i≤j. Se exige entonces la ausencia de cₙ incluso tras las bajadas de todos los lados admitidos. Esta condición refuerza la ausencia de una visita ordinaria a z=Tⁱ(x). Una visita a z aportaría cₙ por bajadas. Para las entradas de las tres ramas se tiene respectivamente z=cₙ, V desde z a cₙ, o D y P hasta T(6j′+1) si la entrada es 16j′+3, seguido por la reducción restante.

[SalidaTerminal.incorporar, mismoIndice y primera](SalidaTerminal.lean) certifican la incorporación, la unicidad y la necesidad de la ausencia. La afirmación sobre la ruta de z hasta cₙ se obtiene también directamente de las ramas descritas.

## Pasos pares

Para una órbita que llega a 1, sea E(a) el número de entradas pares antes de su **primera** llegada. Se tiene E(1)=0. Las igualdades de iterados transmiten la existencia de llegada. En todo paso de bajada de a a d se cumple E(d)≤E(a).

- P y D consumen una entrada par. En R el hijo impar vuelve por T a su padre. Si el hijo es 1 se utiliza E(1)=0.
- Para V se tiene d=⌊a/2⌋ y F(a)=3F(d)=3v con v≡3 módulo 4. La racha impar desde a llega a 3v−1 sin consumir pares. Desde d se obtiene E(d)≤E(v−1), admitiendo el caso d=1. Desde 3v−1 hay dos pasos pares hasta (3v−1)/4. Desde v−1, un paso par y otro impar conducen al mismo sitio, con posible llegada anticipada a 1. De ahí E(d)<E(a).

Para cualquier sₙ que llega a 1, su racha inicial termina en 36n+26=2wₙ. Así para **cada** t∈S(wₙ),

    E(t) ≤ E(wₙ) = E(sₙ)−1.

[ParesTerminales](ParesTerminales.lean) usa una relación de primera llegada y la unicidad de la cuenta. El valor por defecto de la función total en Lean queda fuera de las afirmaciones de descenso. En particular, ningún ciclo de flechas puede contener un terminal que llega a 1.

## Prueba de la recíproca condicionada

Supóngase ahora que x llega a 1 y a está dentro. Para una reducción a n, si cₙ no se usa, sₙ es el sumidero de la componente. Ningún terminal t de S(wₙ) puede pertenecer a ella. En caso contrario habría una ruta orientada de t a sₙ que exigiría E(sₙ)≤E(t), contradiciendo la desigualdad estricta.

Por tanto, con llegada de x acreditada, un paso desde dentro sale exactamente cuando la reducción devuelve el índice del sumidero de la componente. Si el sumidero es 1 no se sale. [SalidaExacta.fuera, exacta y reconocer](SalidaExacta.lean) prueban estos enunciados. El criterio se aplica cronológicamente hasta la primera salida. Una salida posterior al plazo no implica que x carezca de un índice menor en su componente.

## Otra reducción de Collatz

Elegir para cada a positivo un terminal e(a) de S(a). Empezar en e(x). En un terminal sₙ>1 sustituirlo por e(18n+13), sin exigir ahora que cₙ esté usado en una red finita. Detenerse en 1.

**La órbita de x llega a 1 si y sólo si esta iteración termina en 1.** En la ida E decrece estrictamente en cada salto. En la vuelta cada salto conserva la reunión porque sus dos puntas proceden de cₙ por bajadas. [SalidaExacta.reduccion](SalidaExacta.lean) vale para todo selector fijo. La prueba no proporciona una cota previa para E(x) ni demuestra la terminación universal.
