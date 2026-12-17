# Ratón, Leonas, Cigarras y Vicuñas · Dos átomos y el primer intervalo libre

17 de diciembre de 2026 · C178, B169 y A168 · [Precio relativo](RAZON_PRECIO.md) · [Evidencia](evidencia_dos_precios.txt)

En la red P,D,R,V bajo M asociada a T(x)=x/2 en pares y (3x+1)/2 en impares positivos, fijar cₙ=24n+17, pₙ=16n+11, dₙ=18n+13. Cuando se activa el precio cₙ, el mayor de los mínimos de las componentes de pₙ y dₙ en M=cₙ−1 pierde la condición de mínimo, salvo si coinciden. La primera componente contiene la fuente sₙ. Llamar bueno a n si n módulo 9 pertenece a {1,2,4,5,7}.

## Decisión entera

1. Si dₙ es terminal, se pierde m=dₙ y 3H(m)=4m−1.
2. Si dₙ no es terminal y n es bueno, se pierde m=pₙ y 2H(m)=3m+1.
3. En los demás casos toda pérdida cumple 9m≤128n+90.

La afirmación incluye n=0. En los dos primeros casos no hay cierre.

**Vecino posible.** Para un terminal m>1 bajo L con 2L<3m+1, sólo se puede salir de m a (4m−1)/3 por la inversa de D. Si 3L+1<4m tampoco cabe ese vecino. Si m no es 4 módulo 9, el vecino, cuando existe, carece de bajada R. Es 1 módulo 4, su F vale 2m+1≡3 módulo 4 y sólo baja por D de vuelta a m. Sus vecinos mayores ya no caben por el techo. Por tanto bajo cualquiera de las dos condiciones m sigue siendo mínimo. [VecinoPrecio](VecinoPrecio.lean) verifica la invariancia de la lista de uno o dos valores en ambas direcciones.

La primera regla resulta porque 3M+1<4dₙ y pₙ<dₙ. Si dₙ no es terminal, sólo puede bajar por D o V. Su mínimo b cumple 4b≤54n+40 y en particular b<pₙ.

Para n bueno, pₙ es terminal. En efecto F(pₙ)=36n+27 y n no es múltiplo de tres. Además pₙ no es 4 módulo 9 y 2M<3pₙ+1. Así pₙ sigue siendo mínimo. Esto da la segunda regla.

Si n es múltiplo de tres, pₙ baja por R a (32n+21)/3. Si n≡8 módulo 9, se tiene pₙ=dₖ con k=(8n−1)/9. Ya se puede usar cₖ para llegar a pₖ=(128n+83)/9. Esto y la cota de b dan la tercera regla. [DosPrecios](DosPrecios.lean) formaliza las tres.

## Frecuencias y frontera de salto

Con r=v₂(dₙ+1)=1+v₂(9n+7), la condición de terminal exige r≥2 y para cada r así fijado exige una de las dos clases impares módulo 4 del factor (9n+7)/2^(r−1). En efecto dₙ es 1 módulo 3 y se pide F≡3 módulo 4. Por tanto hay una clase módulo 2^(r+1) por r. Sumar desde dos da 1/4. La condición es independiente en densidad del residuo de n módulo 9 por el teorema chino y la cola geométrica. En cualquier intervalo inicial de longitud N el error de estos conteos es O(log(2N)), truncando en r≤⌊log₂(9N+7)⌋+1.

Con λ la [ley por activación](RAZON_PRECIO.md) y P la ley por terminal, se obtiene

| Razón límite q | λ(q) | P(q)=q λ(q)/2 |
|---:|---:|---:|
| 4/3 | 1/4 | 1/6 |
| 3/2 | (3/4)(5/9)=5/12 | 5/16 |

La tercera regla obliga a q≥27/16 en el resto. Esto deja sin otros átomos el intervalo [1,27/16). Los dos juntos suman 23/48 para un terminal uniforme. El límite de la fracción de terminales con H(m)/m≤3/2 es sólo 1/6, pues la segunda familia se aproxima por encima. Para cualquier umbral fijo entre 3/2 y 27/16 se obtiene en cambio 23/48.

En particular, para 1≤K≤27/16 y M=⌊KX⌋, la [fórmula de mínimos](RAZON_PRECIO.md) da

    lim N(X,M)/X = [2−K+(K−4/3)₊/4+(5/12)(K−3/2)₊]/24.

El [control](control_dos_precios.py) coteja 200000 activaciones y verifica las componentes por todas las bajadas hasta n=16384. Encuentra 49998 casos de la primera regla y 83334 de la segunda. La clasificación está formalizada y el paso de los conteos a las masas límite es escrito.
