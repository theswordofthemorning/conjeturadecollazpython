# Ratón, Leonas, Cigarras y Vicuñas · Tiempo de la visita común

17 de diciembre de 2026 · C167, B158 y A157 · [Excursiones finitas](EXCURSION_FINITA.md) · [Evidencia](evidencia_tiempo_techo.txt)

**Para cada entero X≥192·2^258048 hay más de X^(16/25) enteros distintos 1<m≤X cuya primera caída ocurre antes de X^(12/25) pasos y exige superar X^(28/25) antes de caer.** Cualquier camino a un menor usando las cuatro bajadas y sus inversas también supera esa altura. El plazo se refiere a la órbita de T, con T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongada tras el 1. El origen tiene fecha cero y caer significa alcanzar un valor estrictamente menor que m.

## Cuánto tardan las componentes

Usar el [grafo bajo M](TECHO_TERMINAL.md) de todos los positivos hasta M. Para cada componente con fuente cerrada sₙ elegir un vértice cualquiera x y anotar la primera fecha h(x) en que T visita zₙ=27n+20. Se puede elegir incluso el vértice más lento en cada componente. Entonces

    ∑ h(x) ≤ 3M+2.

Para demostrarlo, a cada vértice a de la componente se le permiten las posiciones 0≤i≤ν₂(a+1)+1. La pareja (a,i) representa Tⁱ(a). Se incluye el paso que consume la primera entrada par. Las parejas pueden representar valores por encima del techo.

[TramoTecho](TramoTecho.lean) cubre con esas parejas todas las fechas anteriores a una visita a zₙ. En efecto, tras las posiciones de a viene Q(a)=T²(F(a)−1), donde F(a)=3ʳv para a+1=2ʳv con v impar. En R y V se conserva Q. En P y D se continúa desde T del hijo. Al activar la flecha desde sⱼ se continúa desde T(18j+13), representado por el vértice 18j+13 de la misma componente. Se encadenan estos tramos por la lista hasta llegar a la fuente cerrada.

[EtiquetasTecho](EtiquetasTecho.lean) codifica (a,0) por 2M+1+a. Para i=j+1 y q=⌊(M+1)/2ʲ⌋ usa el entero q+(a+1)/2ʲ−1 en [q,2q). Estos intervalos son disjuntos entre sí y quedan antes de los códigos de posición cero. Así cada código menor que 3M+2 identifica a lo sumo una pareja.

No hay repetición antes de la primera visita, pues se podría acortar el tiempo de llegada. Componentes distintas usan vértices a distintos. Por ello las fechas 0,…,h(x)−1 consumen h(x) códigos diferentes, disjuntos de los reservados por las demás componentes. [TiempoTecho](TiempoTecho.lean) prueba la suma y su consecuencia para H≥1. A lo sumo ⌊(3M+2)/H⌋ componentes tienen algún vértice que tarda al menos H pasos.

## Añadir el plazo a la construcción

Conservar las escalas de [la prueba de altura](EXCURSION_FINITA.md) y tomar

    N = 192·(2^126)^k,   M = 216·(3^26·2^100)^k,   B = 513·(3^51)^k,
    D = 256·(3^51)^k,   H = ⌊4·(2^100)^k/(3^25)^k⌋+1,   J = H+100k.

Para k≥100, tras descartar los mínimos demasiado pequeños quedan al menos B≥2D mínimos distintos m≤N con T^(100k)(zₙ)<m. Como DH>3M+2, menos de D de ellos tardan H pasos o más en llegar a zₙ. Quedan al menos D con caída estrictamente antes de J. [PlazoTecho](PlazoTecho.lean) formaliza la partición y el descarte.

[EscalaPlazo](EscalaPlazo.lean) verifica con enteros J^25≤N^12 y, para k≥2048, Nₖ₊₁^16<D^25. En la primera desigualdad se usa (100k+1)·(3^25)^k≤(2^100)^k. [TodoPlazo](TodoPlazo.lean) elige Nₖ≤X<Nₖ₊₁ y combina ambos márgenes con Nₖ₊₁^28<M^25. La existencia de alguna caída a tiempo implica la misma cota para la primera. Se garantiza una caída, sin deducir que se alcance 1.

## Cálculo independiente

    python3 -B control_tiempo_techo.py --techos 1 7 16 17 1024 65536 262144 --escalas 100 120 2048 2049

El [control](control_tiempo_techo.py) reconstruye las componentes y sigue las órbitas hasta su primera visita. Para M=262144 compara 46609 órbitas en 10923 componentes con fuente cerrada. La suma desde mínimos da 65286 y la de máximos por componente 77598, frente a un límite de 786434. La mayor fecha individual fue 86. La [evidencia](evidencia_tiempo_techo.txt) incluye los casos de borde, las escalas y los axiomas de Lean.

Las mismas posiciones permiten [caracterizar las componentes sin 1 ni fuente cerrada](CICLO_TECHO.md).

La [mejora por primeras marcas](EXCURSION_MARCAS.md) alcanza exponentes 17/20 de cantidad y 43/200 de plazo desde X=2^131072. Su formalización es parcial.
