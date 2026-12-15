# Tritonas y Ratón · Inducción simultánea para parejas y enteros

14 de diciembre de 2026 · [Selección anterior](DESCENSO_MARCAS.md) · [Lean](DosDescensos.lean) · [Control](control_dos_descensos.py) · [Evidencia](evidencia_dos_descensos.txt) · [Recorrido](RECORRIDO.md)

**La parte reservada para la inducción también admite un descenso.** A plazo exterior D e interior H, ambos ≥2, la selección de esta ficha tiene densidad natural en S acotada por

    δ(D,H) < (92/100)(483/500)^(D−2) + (203/100)(483/500)^(H−2).

Con D=H=512 da menos de 66 preguntas por mil millones en densidad. Esto no acota el número de preguntas en cada intervalo de mil millones. La equivalencia con Collatz vale para cada par de plazos finitos. Queda demostrar las preguntas que sobreviven. Una densidad arbitrariamente pequeña no excluye excepciones.

## Qué se compara

Sobre positivos, el atajo T divide por dos al par y lleva al impar a (3n+1)/2, incluso tras 1. P(x) pide una reunión de x y 3x+2 con relojes independientes. La población S consiste en x≡8 módulo 12. Se conservan las [treinta filas y los pesos](TRES_MARCAS.md#óptimo-de-las-treinta) c_M=13, c_N=21, c_O=43. Se usa la [imagen I](DESCENSO_MARCAS.md#cuáles-son-las-entradas-que-reciben-una-salida) de las treinta filas por pasos impares comunes. Para x∈S se escribe x+1=3ᵏa con 3∤a, U=2ᵏa y n=2U−1.

Hay dos clases de afirmaciones que se prueban por rango.

- Para el entero positivo t se pide t∼1 en rango K(t+1), donde ∼ denota reunión de órbitas.
- Para la pareja con argumento z se pide P(z) en rango cᵦ(z+1). Se exige z positivo de marca b en I, con 3∣z+1 y con z par o 81∣z+1. Son las entradas válidas.

El teorema [TresMarcas.Treinta.Doble.reduccion](DosDescensos.lean) de Lean permite cualquier K entero positivo. Para la densidad se fija K=109. A igual rango se resuelven primero las parejas. Una entrada z lleva a x por pasos impares comunes cuando z+1=2ʲb y x+1=3ʲb para algún j≥0. En tal caso P(z) equivale a P(x).

## Las dos formas de pedir P(x)

**Interior.** Se parte de la [selección ponderada](TRES_MARCAS.md#la-reducción-ponderada). Se pide P(x) si además existe una entrada válida z que lleva a x y, para su rango R, falla al menos una de estas dos condiciones,

    existe i≤H con K(Tⁱ(x)+1)<R,
    existe j≤H con K(Tʲ(3x+2)+1)<R.

Pueden usarse fechas distintas. La condición de que falle al menos una es más fácil de satisfacer con el menor rango disponible.

**Exterior.** Se pide P(x) si Tⁱ(3x+2)≥n para todo 0≤i≤D y no hay acceso a una pareja válida de rango ≤K(n+1). Hay dos accesos posibles. Una entrada válida puede llevar directamente a x, o bien x puede pertenecer a una fila con salida y desde la cual se alcance la entrada válida por pasos impares comunes.

**Inducción.** Para resolver P(z), se avanza al par x. El caso x≡2 módulo cuatro se fusiona en dos pasos. En S, si ambos recorridos caen por debajo del rango como se indica arriba, cada uno se reúne con 1 por la hipótesis sobre enteros estrictamente anteriores. Eso prueba P(x). Si falta un descenso se aplica la selección interior. Cuando la selección ponderada no pide la pregunta, la fila o bien se fusiona por la regla de dos pasos en su salida normalizada o bien proporciona una pareja válida de rango estrictamente menor. La imagen I se conserva al avanzar por pasos impares comunes. Así se completa la parte de las parejas en el rango actual.

Para un entero n>1 basta encontrar un menor en su órbita de equivalencia. Fuera de 3,7 módulo 12 ya lo da [la reducción de Ratón](../raton20261212/Contraofensiva.lean). En esos dos restos se usa el [origen de la selección anterior](DESCENSO_MARCAS.md#origen-y-norma-de-selección). Una prueba de P(x) reúne a n con (n−1)/2. Si no hay descenso directo, o se pide P(x) por el exterior o hay acceso a una pareja de rango menor o igual. Esa pareja ya se resolvió. El menor resultante tiene rango estrictamente menor entre los enteros. Esto justifica en particular el uso de ≤ para el acceso y de < en los dos descensos. La necesidad de las preguntas bajo Collatz es inmediata.

## Separación de las dos poblaciones

Para x∈I∩S el menor representante válido es H₄(x), con

    H₄(x)+1=(x+1)(2/3)^max(k−4,0).

En efecto, al venir de una salida de valoración uno o dos se alcanza ese representante al avanzar hasta el primer par o hasta conservar cuatro factores de tres. Los anteriores, si los hay, son impares sin cuatro factores. La marca es la misma en todos los representantes válidos. El acceso desde este representante está garantizado por

    cᵦ(H₄(x)+1) ≤ 43(3/2)⁴ U = (3483/32)(n+1) < 109(n+1).

Por tanto la parte exterior no contiene puntos de I. La interior está incluida en I. A diferencia de la [primera selección con descenso](DESCENSO_MARCAS.md), algunas entradas de las treinta filas fuera de I pueden tener que pedirse en el exterior si el acceso cuesta demasiado. El recuento las incluye.

## Cota por medias de prefijos

Para cualquiera de los dos caminos, fijar los primeros h bits de paridad fija la pendiente Sₕ=3ᵖ/2ʰ, donde p cuenta los impares anteriores a h. A k y prefijo fijos, los cocientes de alturas con una unidad añadida tienden a sus pendientes. Las comparaciones son afines y se estabilizan en cada progresión. Lo mismo vale para las condiciones de acceso a través de una fila al fijar sus cifras binarias y la unidad ternaria. Como k≥l tiene masa 3^(1−l), se puede pasar de un corte finito en k a la densidad total con error controlado.

Las medias se toman en los restos de S. Condicionando por k, las unidades U módulo 81 son uniformes. Las paridades iniciales son 00 desde x y 01 desde 3x+2. En cada recorrido por separado los bits siguientes admiten ambos valores con igual peso, por levantamiento binario. Los datos ternarios son independientes de estas paridades por coprimalidad. No se presupone independencia entre los dos caminos. Escribiendo ρ=(1+√3)/(2√2), la media de √Sₕ es (1/2)ρ^(h−2) a la izquierda y (√3/2)ρ^(h−2) a la derecha.

**Interior.** Si falla el descenso izquierdo en todas las fechas hasta H, en particular falla en H. En el límite de la progresión se exige

    S_H ≥ (cᵦ/K)(2/3)^max(k−4,0).

En el derecho el umbral es la tercera parte porque 3x+3=3(x+1). Para un umbral t la indicadora de S_H≥t está acotada por √(S_H/t). Sumando las dos cotas, el prefactor de ρ^(H−2) es a lo sumo

    (2√K/54) [ (2/3)·14/√13 + (1/3+(g−1)/81)(27/√13+1/√21+1/√43) ],
    g = ∑_{k≥1} (2/3ᵏ)(3/2)^(k/2) = 2√(3/2)/(3−√(3/2)).

Los 14 restos corresponden a k=1. Desde k=2 hay 27, 1 y 1 por marca. El recorte de k en cuatro añade (g−1)/81 a la masa 1/3. El prefactor queda por debajo de 203/100.

**Exterior.** Se exige S_D≥(2/3)^(k+1) desde 3x+2. Fuera de I hay 40 unidades a k=1 y 25 desde k=2. Sin descontar siquiera el acceso por fila, el prefactor de ρ^(D−2) está acotado por

    √(9/8) [15·(2/3)√(3/2)+25g]/54 < 92/100.

El [verificador](control_dos_descensos.py) acota cada raíz por arriba con enteros y comprueba ρ<483/500. La misma técnica aplicada sólo al descenso directo, pidiendo P siempre que persista el derecho y prescindiendo de las filas, da por sí sola el prefactor menor que 3/2 de [la prueba anterior](DESCENSO_MARCAS.md#límite-y-error) sobre todo S. Por ello la cota conjunta a plazos iguales no mejora esa cota sencilla. El interés de separar los plazos es poder mantener D corto y aprovechar el orden de inducción en las preguntas que reciben una salida.

## Recuento del exterior y cotas con H fijo

Si x=R+2ᴸt está en una fila de salida y=Y+bt, escribir m=4−v₃(y+1) y r=min(m,v₂(y+1)). El menor rango de salida es cᵦ(3/2)ʳ(y+1). La falta de acceso por fila exige que supere 2K(2/3)ᵏ(x+1). El primer exponente k+r que lo permite es el menor e tal que

    cᵦ b(3/2)ᵉ ≥ 2K·2ᴸ.

Para la densidad basta este umbral porque la corrección en (y+1)/(x+1) es estrictamente positiva y tiende a cero. Para los enteros concretos el [control](evidencia_dos_descensos.txt) comprueba también el lado inferior. Hasta e−2 se usa la razón en el resto R. En e−1 se usa además x+1≥3^(e−1−m). En las treinta filas e−m≥8.

Dieciséis bits bastan para conocer la fila y r. Se inicializa el mínimo k en e−r en las filas y en uno fuera de ellas. Luego se actualiza por [las pendientes de persistencia](DESCENSO_MARCAS.md#conteo-exacto-para-plazos-finitos) y se suma la masa fuera de I. Una segunda implementación a D=16 usa diferencias de los sitios físicos de dos levantamientos, con cálculo directo de los dos umbrales.

| D | Cota inferior por mil millones | Cota superior por mil millones |
|---:|---:|---:|
| 16 | 73980826 | 73980871 |
| 32 | 21005885 | 21005930 |
| 64 | 3147244 | 3147289 |
| 128 | 142432 | 142477 |
| 256 | 693 | 738 |

En toda la tabla H=512. La cota inferior sólo cuenta el exterior y la superior añade la cota del interior. Las cifras son cotas de densidad, redondeadas hacia fuera. No requieren enumerar las parejas de palabras de 512 bits.

## Reproducción y límite

En la carpeta de la ficha con [DescensoMarcas](DESCENSO_MARCAS.md#verificación) ya compilado en el mismo `LEAN_PATH`,

```bash
set -eo pipefail
lean -R .. -o "$LEAN_PATH/DosDescensos.olean" DosDescensos.lean
python3 -B control_dos_descensos.py --hasta 256 | diff -u evidencia_dos_descensos.txt -
```

Lean 4.32.2 certifica la equivalencia con Collatz, con sólo propext, Classical.choice y Quot.sound en las consultas de axiomas. Las densidades, la elección K=109 y las cotas de las dos poblaciones son pruebas escritas y cálculos racionales. Queda caracterizar las preguntas interiores que sobreviven a todo plazo.
