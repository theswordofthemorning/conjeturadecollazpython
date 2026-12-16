# Ratón, Leonas, Cigarras y Vicuñas · Tres clases al plazo de 6h/5

16 de diciembre de 2026 · [Criba inicial](CRIBA_IZQUIERDA.md) · [Dos relojes](VISITANTE_TRES.md) · [Prueba en Lean](TresClasesIzquierda.lean) · [Bordes](BordeTresClases.lean) · [Inducción](InduccionTresClases.lean) · [Evidencia](evidencia_visitante_tres.txt)

**Para h≥20 y 2ʰ≤k<2^(h+1), si el extremo izquierdo carece de contacto al plazo H=⌊6h/5⌋, entonces**

    k ≡ 21 o 63 (mod 64),    o    k ≡ 303 (mod 512),    o    k = 39 768 215.

La excepción es real en h=25. El primer contacto izquierdo llega en 32 pasos, dos después del plazo. Ambos extremos de esa pareja llegan a 1. En la inducción se puede retirar el índice excepcional por completo. Quedan las tres progresiones como condición necesaria para la parte izquierda.

## Mapa y criterio

T(n) vale n/2 para n par y (3n+1)/2 para n impar, en enteros positivos y continuando después de 1. Para k≥0 se escriben x=xₖ=9k+2 e y=yₖ=81k+20. Hay **contacto izquierdo** si Tⁱ(x)=Tʲ(b) con b=xₗ o yₗ, 0≤l<k, 0≤i,j≤H. Para el derecho se parte de y. Cada lado tiene **apoyo** si tiene contacto o si algún sitio z de su propio prefijo satisface 12(z+1)≤x. La **reunión directa** compara los dos prefijos de la misma pareja.

La [criba a veinte pasos](CRIBA_IZQUIERDA.md#las-siete-clases) obliga a estar en una de siete progresiones si falta el contacto izquierdo. Vamos a tratar las cuatro que no aparecían entre los pendientes del primer lado en h=20.

## Dos visitas cortas

Para k=16m+14 se tiene T⁴(x)=9m+8. Las siguientes identidades con l<k cubren la clase 131070 módulo 131072.

| m | l | j | Tʲ(xₗ) |
|---|---|---:|---|
| 3v | 8v+2 | 3 | 27v+8 |
| 3v+1 | 2v+1 | 1 | 27v+17 |
| 3v+2 | 32v+30 | 5 | 27v+26 |

Para k=128v+55 se tiene T⁷(x)=81v+35=T³(9(24v+10)+2), con 24v+10<k. Esto cubre 233015 módulo 524288. Las dos pruebas están en [RachaVisitante](RachaVisitante.lean), mediante las progresiones del visitante.

## Los dos vecinos de una racha

Supongamos que z=Tᵖ(x), p≥1, z≡5 módulo 9, 2z+1<x y z+1=2ⁿu con n≥1 y u impar. Los enteros (z−1)/2 y 2z+1 son sitios de la forma xₗ con l<k. Después de n pasos impares desde z se llega a F−1, con F=3ⁿu. Para M≡3 módulo 4,

    T²(3M−1) = T²(M−1) = (3M−1)/4.

En efecto 3M−1 es múltiplo de cuatro y (M−1)/2 es impar. Hay dos posibilidades.

- Si F≡1 módulo 4, el vecino (z−1)/2 llega a F/3−1 en n−1 pasos. Se aplica la identidad con M=F/3.
- Si F≡3 módulo 4, el vecino 2z+1 llega a 3F−1 en n+1 pasos. Se toma M=F.

El [contacto](RachaVisitante.lean) usa i=p+n+2 y j=n+1 o n+3. En ambos casos j≤i. Para las dos clases restantes la traslación por paridades da la tabla siguiente. Escribir A=2ⁿs con s impar y u=3s.

| Clase de k | p | z | A=(z+1)/3 |
|---|---:|---|---|
| 682 módulo 2048 | 2 | (9k+2)/4 | (3k+2)/4 |
| 4247 módulo 16384 | 5 | (81k+25)/32 | (27k+19)/32 |

Al sustituir la clase se obtiene z≡5 módulo 9, 2z+1<x, A par positivo y A<2^(h+1). Así n≤h. Para la primera clase basta h+4≤H. Para la segunda basta h+7≤H, que vale desde h=35.

## Las dos fechas de borde

Si la construcción excede el plazo en la segunda clase, entonces

    20≤h≤34,    H−6≤n≤h,    27k+19=2^(n+5)s,    2ⁿs<2^(h+1).

Se sigue n≥h−2 y por tanto s<8. Al imponer s impar y 2^(n+5)s≡19 módulo 27, la [tabla finita en Lean](TresClasesIzquierda.lean) deja sólo (n,s)=(20,5) o (25,1). El [control independiente](control_visitante_tres.py) invierte 27 módulo 2^(H−1) en cada franja. Encuentra los mismos índices.

| h | H | k | i | b | j | Tⁱ(x)=Tʲ(b) |
|---:|---:|---:|---:|---|---:|---:|
| 22 | 26 | 6 213 783 | 0 | y de l=2 182 069 | 8 | 55 924 049 |
| 25 | 30 | 39 768 215 | 32 | x de l=5 592 405 | 26 | 635 466 457 082 |

Para la segunda fila se certifica que a 31 ambos lados carecen de apoyo y de reunión directa. Por monotonía vale también a 30. En particular, para un entero c≥0, el enunciado universal que restringe la falta de contacto izquierdo a las tres progresiones usando H+c es válido **si y sólo si c≥2**. [BordeTresClases.optimo](BordeTresClases.lean) prueba ambas direcciones.

En h=20, los índices 1 048 917, 1 055 023 y 1 097 087 representan respectivamente 21 módulo 64, 303 módulo 512 y 63 módulo 64. Los tres carecen de ambos apoyos y de reunión directa a 24. Cada progresión es necesaria para esta cobertura. El plazo creciente también importa. En k=27 962 026 de la clase 682 módulo 2048 faltan ambos apoyos y la reunión a 25. El contacto izquierdo llega en 26, dentro del plazo 28 de su franja. La [verificación de ausencias](TrioAislado.lean) usa los dos prefijos de la pareja, repitiendo uno de ellos, y descarta por preimágenes todos los extremos anteriores.

## Inducción simultánea

Para todo k positivo elegimos h=max(20,⌊log₂ k⌋) y H=⌊6h/5⌋. Este convenio da 24 pasos por debajo de 2²⁰. La demostración de las tres clases sólo requiere 0<k<2^(h+1) y h≥20. Llamamos candidato a un k de las tres progresiones que también pasa el [criterio exacto de los relojes (20,3)](VISITANTE_TRES.md#criterio-exacto).

La [reducción en Lean](InduccionTresClases.lean) combina la clasificación y la [inducción simultánea](INDUCCION_AISLADAS.md). Para k=0 los dos extremos llegan a 1 en 1 y 6 pasos. Para k=39 768 215 se certifican 287 y 306 pasos hasta 1. La afirmación de que todo positivo llega a 1 equivale a las siguientes obligaciones.

1. Para todo k positivo con apoyo en x, sin apoyo en y y sin reunión directa, probar que x e y acaban reuniéndose.
2. Sólo para candidatos, si falta el apoyo en x y no hay reunión directa, probar que acaban reuniéndose.
3. Sólo para candidatos, si faltan ambos contactos y todos los sitios de los dos prefijos están por encima del corte, probar que algún lado alcanza el corte o un contacto en algún plazo finito. Esto sigue siendo necesario si ya hubo reunión directa.

La segunda y la tercera obligación requieren ausencia de contacto en x. Fuera de la excepción, esa ausencia fuerza las tres progresiones y la condición de los relojes cortos. Si falta el apoyo en y y lo hay en x se aplica la primera obligación. La implicación recíproca usa la llegada a 1 y el extremo x₀=2. La equivalencia mantiene abiertas las tres obligaciones. La [reducción del lado derecho](CORTE_DERECHA.md#qué-exige-ahora-la-inducción) restringe las fechas de reunión y corte de la primera.

En el [inventario por cálculo](evidencia_visitante_tres.txt), las tres progresiones conservan 3894, 948 y 220 restos binarios, respectivamente. Todos son ordinarios. Se obtienen 19·5062=96 178 clases candidatas por período de 28 311 552. Este subtotal se calculó en Python. Lean verifica el criterio de candidato y la reducción. Esta cuenta no determina cuántos índices carecen de apoyo al plazo creciente.

## Reproducción

Con [los objetos del visitante](VISITANTE_TRES.md#reproducción), [Triangulo](Triangulo.lean) y [TrioAislado](TrioAislado.lean) disponibles en LEAN_PATH, desde esta carpeta ejecutar

    lean --version
    for f in RachaVisitante TresClasesIzquierda BordeTresClases InduccionTresClases
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_visitante_tres.py --bordes

Los [axiomas y controles](evidencia_visitante_tres.txt) incluyen el barrido de las congruencias de borde, los contactos explícitos, las dos llegadas a 1 y el control por preimágenes sin límite de tamaño de entero. La clasificación universal depende de las identidades y de la reducción a una tabla finita.
