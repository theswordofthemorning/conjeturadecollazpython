# Ratón, Leonas, Cigarras y Vicuñas · Orden de los antecedentes

16 de diciembre de 2026 · C80, B71 y A70 · [Lista inversa completa](REGRESO_TOTAL.md) · [Aplicación a pendientes](PLAZOS_EXTERIORES.md) · [Evidencia](evidencia_regreso_total.txt)

## Una etiqueta común en fecha cero

Con T positivo y xₗ=9l+2 como en [el primer regreso](REGRESO_TOTAL.md#retorno-sin-restricción-de-índice), fijar el destino xⱼ. Escribir 4j+1=3ᵉv, con 3∤v. Todos los antecedentes xₗ llegan por [bajadas](HUELLAS_PREFIJO.md#cadenas-decrecientes) al mismo número

    C = 2ᵉ·3v−1.

En particular, cualquier hoja terminal de C pertenece a todas sus huellas en fecha cero. Si se usan como lados admitidos, están conectados directamente entre sí, aunque el propio xⱼ no esté admitido.

En la [parametrización inversa](REGRESO_TOTAL.md#lista-inversa-exacta), aplicar P las 2p veces iniciales. Queda a+1=2ʳ·3^(i+1)v, con i=e+1−r−b. Mientras i sea positivo, R está permitida y multiplica a+1 por 2/3. Después de i pasos se obtiene C si b=1 o 2C+1 si b=0. En este último caso F(2C+1)=36j+9≡1 módulo 4 y V da C. [ComunRegreso.camino y comun](ComunRegreso.lean) certifican el camino y la existencia de una hoja común. No se supone que todos los conjuntos de hojas sean iguales.

## Los dos menores

Denotar por m y n los dos menores índices de origen, m<n. Como C≡2 o 5 módulo 9, se tiene exactamente una de las siguientes filas.

| C módulo 9 | xₘ | xₙ | n |
|---|---|---|---|
| 2 | C | 4(2C+1) | 8m+2 |
| 5 | 2C+1 | 4C | 2m |

Son los dos casos i=0. Si i>0 se tiene a≡8 módulo 9, p=2 y xₗ=16a≥16C. Esta cantidad supera a los dos valores de la fila. Además, cada uno de esos otros índices es 14 módulo 16.

Así **el menor índice es el único distinto de 2 módulo 4 y el segundo es el único congruente con 2, 6 o 10 módulo 16**. En efecto, para i=0 los valores C y 2C+1 no son múltiplos de cuatro. Si e=0 se tiene C=12j+2. Para e≥1 ambos son impares. El primero da la [biyección anterior](BIYECCION_RETORNO.md) y el segundo da otra biyección sobre todos los destinos. [OrdenRegreso](OrdenRegreso.lean) y [DosMenoresRegreso](DosMenoresRegreso.lean) verifican el orden, la existencia y la unicidad. Aquí se ordenan índices l, antes de sustituir algunos x por su representación y de código inferior.

## Máximo de las fechas de regreso

El tiempo máximo entre todos los antecedentes de xⱼ es **e+6**. Para r≤e usar 2p+r+2≤e+6. Si r=e+1 se tiene b=0 e i=0, luego p≤1. La elección r=e y b=0 da i=1, p=2 y alcanza la cota. [TiempoRegreso.maximo y alcanza](TiempoRegreso.lean) prueban ambos extremos.

Para el destino yₘ escribir ahora E=ν₃(4m+1). En este caso e=E+2. Si yₘ es un [apoyo perdido](APOYO_OMITIDO.md#la-restricción-ternaria) con H≥D(h), E≤5. Hay exactamente 7+2E antecedentes y su tiempo máximo es E+8≤13. Esto vale también para antecedentes de índices fuera del rango de la red. No da una fecha máxima de llegada a 1.
