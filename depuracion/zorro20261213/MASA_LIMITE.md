# Ratón, Leonas, Cigarras y Vicuñas · Masa de cada mínimo fijo en la mitad nueva

16 de diciembre de 2026 · C147, B138 y A137 · [Contraste](CONTRASTE_FASE_TRES.md) · [Lean](TransferenciaMasa.lean) · [Evidencia](evidencia_literatura.txt)

**Deducción condicional.** Con los resultados de Leen indicados abajo, al crecer L y H la proporción de la mitad nueva que recibe cada mínimo permanente tiende a la densidad de su clase de reunión completa. La masa conjunta de todos los mínimos transitorios tiende a cero como proporción. La incógnita decisiva es cuánta masa permanente queda fuera de la clase de 1.

## Comparación con el antecedente más cercano

[Weaver, discusión 111, 23 de noviembre](https://rstation.ai/r/collatz/posts/111) ya propone seguir la masa por mínimo fijo y deducir un criterio sublineal. En su grafo se cortan los vértices a altura X. Su límite por componente lleva un factor κ≈0,593 por los picos que escapan del corte. [Weaver 215, §8](https://rstation.ai/problems/collatz/papers/215) explica cómo separar fechas tempranas y tardías mediante el máximo antes del mínimo. Aquí el parámetro L limita los índices y H permite un prefijo de T sin techo. Por eso hay que recalcular el factor y tratar los códigos elegidos.

Tomamos de [David Leen, *Brownian motion in Collatz orbits*](https://doi.org/10.5281/zenodo.23269488) los siguientes dos insumos. Se consultó el PDF de octubre conservado en el laboratorio, cuya huella figura en la evidencia. No se verificaron todas sus dependencias.

* Teoremas 1 y 3 y corolario 3.8. El mínimo orbital m(x) tiene ley límite (pᵣ) de masa uno en los enteros positivos y la misma ley en cada progresión fija. Vale también en ventanas proporcionales por diferencia de conteos.
* Corolario 1.2(d). Para x uniforme hasta X y τ primera fecha del mínimo, el máximo de ln(Tʲx/x)+Dj hasta τ, dividido por √ln x, es acotado en probabilidad, con D=ln(4/3)/2>0. Usamos sólo esta consecuencia de la convergencia en ley. La acotación se hereda al restringir a una progresión fija en ventana proporcional porque su proporción es positiva.

Para la positividad se usa aparte [Mazur, *Positive Lower Density of Collatz Predecessors*](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/). Su enunciado es por objetivo fijo coprimo con tres y para el mapa ordinario. Estamos interesados en la clase completa de reunión, que coincide para el atajo y el ordinario. Si una visita ordinaria se salta al abreviar, el paso par siguiente conduce a un sitio común. La prueba externa en Lean no se recompiló aquí.

## Unidad y ley

En positivos, T divide al par por dos y manda al impar a (3x+1)/2, incluso tras pasar por 1. En [Red(L,H)](RED_HUELLAS.md) usar L=2^(h+1) y contar una vez cada x=9k+2 para L/2≤k<L. Hay L/2 votos. Sea V el menor [código elegido](INDUCCION_IMPARES.md) de la componente de x. Siempre existe, pues un lado izquierdo tiene un elegido en su componente ya a plazo cero.

Sean C las clases por reunión de dos órbitas de T a tiempos finitos arbitrarios. Cada clase posee un elegido, por descenso a una hoja y elección del lado que la contiene. Sea v(C) el menor de todos sus códigos elegidos y z su origen. Como m(x) se alcanza siempre en un número finito de pasos, x∈C equivale a m(x)∈C, aun en una órbita divergente. Definir

    d(C) = Σ_{r∈C} pᵣ,       μ(v(C)) = d(C),       μ(v)=0 en los demás códigos.

La masa total es uno. La ley discreta de m(x) converge en variación total por truncamiento a r≤R y control de la cola. Su imagen por r↦v(C(r)) también. Mazur implica d(C)>0 para cada C, porque z≡2 módulo 9 y la clase contiene a todos sus visitantes ordinarios.

## Del máximo de altura a la conexión

Para todo ε>0 se cumple, bajo los dos insumos de Leen,

    lim_{J→∞} limsup_{h→∞} P(∃ j con J<j≤τ y Tʲx ≥ εx) = 0.        (1)

En efecto, poner b=⌊h^(2/3)⌋. Desde b hasta τ, visitar esa altura exigiría un máximo de retraso de al menos Db+ln ε, que dividido por √ln x tiende a infinito. Hasta b las paridades son exactamente bits justos bajo la elección uniforme de k, porque 9 es impar y 2ᵇ divide L/2. Si Kⱼ es el peso, Tʲx/x está entre 3^Kⱼ/2ʲ y esa cantidad más (3/2)ʲ/x, por inducción afín. El error tiende a cero uniformemente hasta b. La ley fuerte para bits justos da 3^Kⱼ/2ʲ→0 casi seguramente, y la probabilidad de exceder ε/2 alguna vez después de J tiende a cero. Esto prueba (1) sin condicionar las paridades a ser mínimo de la red.

Fijar R. Para cada r≤R elegir una reunión de r con el origen z de v(C(r)). Son finitos caminos y sus alturas e índices son acotados independientemente de L. Si m(x)=r, seguir x hasta r y añadir el camino elegido. Para L grande, la parte fija y la del lado z caben bajo (9L+2)/16. Por (1) con ε=1/16, si H→∞, salvo una proporción o(1) también caben las fechas de x posteriores a H hasta τ, pues x<9L. El prefijo hasta H es gratuito.

[TransferenciaMasa.encuentro](TransferenciaMasa.lean) y [RedSinPlazo.altura](RedSinPlazo.lean) dan el enlace a z. Basta que la imagen de cada paso que incorpora una hoja nueva después del prefijo esté bajo el techo. A la inversa, todo enlace implica reunión verdadera. Así, en esos casos V=v(C(x)). El resto tiene proporción límite superior a lo sumo Σ_{r>R}pᵣ. Haciendo crecer R resulta

    P(V≠v(C(x))) → 0,       Σ_v |P(V=v)−μ(v)| → 0.                 (2)

La segunda conclusión se obtiene acoplando las dos etiquetas del mismo x y usando la convergencia de la ley de v(C(x)). Vale para cualquier H(h)→∞, incluido ⌊6h/5⌋. En particular, si f(h)→∞, la masa relativa de V≥f(h) tiende a cero. Ninguna tasa de convergencia ni fecha individual se deduce de esta prueba.

## Qué queda incluso a plazo cero

Con cualquier H≥0, para C fija se obtiene

    liminf P(V=v(C)) ≥ d(C)/64.                                    (3)

Imponer 32∣x cuesta 1/32 en la mitad nueva. Los cinco primeros pasos son pares y no aportan hojas nuevas, como certifica [cinco](TransferenciaMasa.lean). Poner y=x/32. Para J fijo, las primeras J paridades de y tienen en el límite la ley justa independiente de m(x), por el teorema 3 aplicado a cada progresión que fija esos bits y las cinco divisiones. Para cada j positivo fijo, Tʲy<2y se decide en el límite por 3^Kⱼ/2ʲ<2, sin empate posible. El proceso 3^Kⱼ/2ʲ en bits justos es una martingala positiva de media uno. Deteniéndola en el primer cruce de dos o en J, la probabilidad de cruce es a lo sumo 1/2.

Para r≤R en C queda así al menos pᵣ/64 en el límite, medido sobre toda la mitad, con m(x)=r y las primeras J fechas desde y bajo 2y. Las fechas posteriores hasta τ que alcanzan 2y=x/16 cuestan o(1) al tomar primero h y luego J grandes por (1). La trayectoria desde r y la de z hasta el encuentro vuelven a ser fijas. Sumar en r≤R y luego aumentar R prueba (3). El factor 1/64 es suficiente y no se afirma óptimo. La [cota con tablas verificadas](MITAD_NUEVA.md) conserva interés por ser uniforme en el objetivo y prescindir de estas hipótesis analíticas.

## Criterio para la inducción

Denotar por B(h) el máximo número de izquierdos de la mitad nueva en una sola componente con mínimo elegido positivo, o cero si no hay ninguna. Por (2), con H→∞,

    2B(h)/L → sup_{v>0} μ(v),         P(V≠0) → 1−d(C(1)).

Con Leen y Mazur, **Collatz equivale a que B(h)/L tenga límite inferior cero**. Si todos llegan a 1, sólo hay una clase, de código cero. Si alguien falla, su clase tiene un mínimo permanente de masa estrictamente positiva. Por (3), la suficiencia de una subsucesión con B(h)=o(L) vale incluso con H=0. La necesidad a plazo cero no se concluye aquí.

Lo anterior identifica la cantidad que habría que controlar. La [medición](CONTROL_LITERATURA.md) no demuestra que el límite sea cero. El paso que falta es descartar masa lineal en una misma componente positiva fija. Mejorar sólo la cota para mínimos nuevos no resuelve ese paso. La formalización local cubre las implicaciones finitas de conexión. Los límites, el acoplamiento y la aplicación de los preprints son argumentos escritos condicionales.
