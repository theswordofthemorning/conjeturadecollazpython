# Ratón, Leonas, Cigarras y Vicuñas · Prescribir el primer descenso en red

17 de diciembre de 2026 · C265, B256 y A255 · [Segunda hoja](SEGUNDA_HOJA.md) · [Red de índices impares](INDUCCION_IMPARES.md)

[La extensión posterior](INTERVALO_RED.md) incorpora todas las fechas de 1 a 177 a este resultado.

## C265 · Cada fecha de 178 a un quinto de la altura

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado después de 1. En la franja 2^h≤p<N=2^(h+1) se toma el derecho x=81p+20 de código 2p+1. En la red completa de ambos lados de índices 0≤k<N se permiten las bajadas gratuitas P,D,R,V en todas las fechas de 0 al plazo de la red. Un descenso pide un camino a un elegido de código inferior.

**Para h≥200000 y para cada entero 178≤d≤⌊h/5⌋ hay al menos 2^(3h/100) índices elegidos p≡3 módulo 8 con las tres propiedades siguientes.**

1. El lado x está aislado hasta d−1.
2. A fecha d hay un enlace directo a un lado izquierdo elegido de índice q=(9p−3)/16<p. Es por tanto la primera fecha de descenso en red.
3. Todas las hojas propias hasta d son de tamaño al menos 54p+13. El código distinguido mínimo en el propio lado sigue siendo 2p+1.

Se cuentan índices por fecha. Los conjuntos correspondientes a fechas distintas son disjuntos. El umbral 178 viene de una condición suficiente. No hay aquí una afirmación sobre el intervalo entre los [primeros plazos ya conocidos](RED_DOS_FECHAS.md) y 178. El [plazo conjunto](FECHA_CONJUNTA.md) prolonga la tercera garantía.

## B256 · Un encuentro entre palabras de distinto peso

### La clase de partida

Poner R=d−3, Q=⌊(17(d−1)+30)/7⌋+1. Imponer

    p≡0 módulo 3^Q,       x+1=2^R u,       3^(R+7)u ≡ −5113563 módulo 2^21.

El último resto exige que u sea impar. Tomar y=T^R x=3^R u−1 y escribir yᵢ=Tⁱy. La palabra de 21 paridades desde y es

    011101000000000001101.

Para verificarlo, las letras 0 y 1 representan par e impar en orden cronológico. En una palabra de longitud L y peso v se computa el entero b que cumple

    2^L(T^L y+1) = 3^v(y+1)+b.

Desde b=0, el paso i contado desde cero triplica b si es impar y le suma 2ⁱ si es par. Estas fórmulas se refieren al valor de entrada en el paso. Para el bloque indicado salen v=7 y b=5113563. La congruencia final decide todas las paridades porque determina un único y módulo 2^L y cada palabra se realiza en una clase por la biyección de paridades.

En particular t=y/2 tiene ν₂(t+1)=3 y F(t)≡3 módulo 4, al seguir tres impares, un par y un impar desde t. Se cumplen las hipótesis de [C264](SEGUNDA_HOJA.md) con B=3, R≥175 y E=R+2=d−1, incluida la condición de exclusión de lectores de s=54p+13. Hasta d−1 el lado está aislado y sólo lee s y t.

### El lector y la hoja compartida

Poner A=(x+1)/16−1. Es el lado izquierdo 9q+2 con q=(9p−3)/16, q≡5 módulo 8 y q≡6 módulo 9. Está elegido y tiene código inferior. Sea z=T^(R−4)A y zᵢ=Tⁱz. Entonces y+1=81(z+1). Se obtienen estas dos filas.

| Comienzo | Primeras 18 paridades | Peso | b |
|---|---|---:|---:|
| y | 011101000000000001 | 5 | 393411 |
| z | 011110100101001100 | 9 | 393411 |

La segunda fila se realiza porque la congruencia de la primera se conserva al cambiar 3⁵(y+1) por 3⁹(z+1). En particular y₁₈=z₁₈. El encuentro ordinario está en fechas R+18 y R+14 de x y A.

Es posible anticiparlo. En fecha d se tienen y₃ y z₇. Escribir a=y₁₇. En el lado derecho dos D y diez P llevan de y₃ a a. En el izquierdo dos P, dos D y una P llevan de z₇ a z₁₄. El bloque 1100 da z₁₄=16r+3. Como F(z₁₄)=9(4r+1)≡1 módulo 4, una V y una D llevan a 6r+1. Éste es a porque z₁₈=9r+2=y₁₈=(3a+1)/2. El lector puede usar también la fecha R, con dos D iniciales desde z₄ hasta z₈ y luego la misma ruta desde z₈.

El bloque 1101 en y₁₇ da a≡11 módulo 16. La identidad 2^17(a+1)=3⁴(y+1)+131137 da a≡22 módulo 27. Así a es terminal, pues F(a)≡3 módulo 4. Los dos lados comparten directamente esta hoja.

### Los códigos propios y el recuento

En y₃ el [reloj λ](PLAZO_HOJAS.md) sigue D,D, diez P y la racha de dos impares de a. El [prefijo exacto](PREFIJO_EXACTO.md) cubre las visitas a 20 módulo 27 hasta R+21. Tras la racha inicial las únicas son y₂, y₆, y₁₈, y₂₁. Se comprueba iterando los bits escritos desde y≡−1 módulo 27. La última imagen es mayor que 5, así que no aparece la etiqueta 1. Las dos primeras visitas ya daban s,t. Las dos últimas dan (8a−5)/9 y a por [la valoración de la fuente](RELOJ_SEIS_QUINTOS.md#2-comienzo-de-impares-y-visita-excepcional). En y₁₈ se usa 4y₁₈+1=3(2a+1) con ν₃(2a+1)=2.

De R≥175 resulta a+1≥(3/2)^R(x+1)/2^17>8(x+1), y la misma cota sirve para t+1. Todas las hojas añadidas superan s, que ya da código 2p+1. El [umbral de la marca](FECHA_ELEGIDA.md#antes-de-los-bloques) basta para excluir un código menor.

Las dos congruencias fijan una clase módulo K=2^(d+18)3^Q. Con 7Q≤17d+20, 3^200<2^317 y h≥200000,

    log₂K < d+18+317Q/200 ≤ h−3h/100−1.

Los períodos completos dentro de la franja dan la cota anunciada. [FechaRed](FechaRed.lean) verifica las palabras, el encuentro, el código del lector, la aritmética de la hoja común, los restos y el margen de conteo. [Axiomas](evidencia_lean_fecha_red.txt). La identificación de las lecturas, el uso de C264 y la conclusión por clases son argumentos escritos.

## A255 · Contraste sobre la misma pareja

[Control](control_fecha_red.py) · [Evidencia](evidencia_fecha_red.txt)

Se toman ambos extremos de cada progresión no vacía. Se recorren las dos palabras bit a bit, se cruzan las ramas libres y se comprueban por el reloj de pares las hojas en d−1 y d y la primera lectura de a desde A en R. Esta última comprobación se hace para d≤1000 y h≤10000. Para las alturas mayores se contrastan el salto inicial por enteros, las dos palabras, el enlace, sus congruencias y el tamaño de la progresión. La exclusión de otros lectores se justifica mediante C264.

Las filas «clase» dan altura, fecha, cifras binarias del período y del número de soluciones, y extremos distintos. En h=200000 y d=40000 el número de soluciones tiene 6011 cifras binarias. En los bordes fuera de hipótesis se indican por separado las comparaciones de (8a−5)/9 y a con s. En d=16 ambas hojas son menores en los dos extremos. En d=177 se conserva el tamaño, sin deducir el aislamiento.

```sh
python3 -B control_fecha_red.py --fechas 16 177 178 179 180 256 500 --alturas 1000 2000 10000 200000 200001 200005
```

Compilar FechaRed con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
