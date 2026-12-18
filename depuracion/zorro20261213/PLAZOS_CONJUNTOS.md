# Ratón, Leonas, Cigarras y Vicuñas · Dos plazos en el mismo índice

17 de diciembre de 2026 · C263, B254 y A253 · [Seis quintos](RELOJ_SEIS_QUINTOS.md) · [Aislamiento](AISLAMIENTO_QUINTO.md)

## C263 · Qué se puede exigir simultáneamente

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, continuado tras 1. En la franja 2^h≤p<2^(h+1) se cuentan índices elegidos p≡3 módulo 8. Se lee desde yₚ=81p+20 a fechas 0…H con todas las bajadas gratuitas P,D,R,V. El aislamiento a fecha E se refiere a la red completa de los lados 9k+2 y 81k+20 con 0≤k<2^(h+1), a plazos 0…E iguales para todos los lados.

Fijar c≥0 entero. Para toda h suficientemente grande se obtienen las siguientes garantías. En cada fila **cada índice contado** cumple todas las condiciones de esa fila. No se suman las filas.

| Plazo H sin código propio inferior a 2p+1 | Plazo E sin vecino | Número de índices al menos |
|---|---|---:|
| ⌊6h/5⌋+c | ⌊h/600⌋ | 2^(h/5) |
| ⌊29h/24⌋+c | Sin condición | 2^(5h/24) |

En particular la segunda fila también mejora la cuenta para el mero fallo a seis quintos. Ambas construcciones garantizan que todas las hojas propias hasta H son de tamaño al menos 54p+13. La [obstrucción a plazo corto](AISLAMIENTO_QUINTO.md) llega a ⌊h/5⌋ si se renuncia a la exigencia larga. Ninguna fila concluye que la red completa deje de tener descenso hasta H.

## B254 · Filtrar ventanas también en la terminación

Usamos la notación y las ecuaciones (3) a (11) de [B251](RELOJ_SEIS_QUINTOS.md#b251--construcción-de-los-índices). Los ajustes siguientes permiten reducir la longitud que se reserva a las rachas de impares. Los márgenes se detallan porque los anteriores no bastan con las nuevas longitudes.

### La clase y el presupuesto

En la primera fila tomar E=⌊h/600⌋, Q=⌊(17E+30)/7⌋+1, módulo impar M₀=3^Q y residuo cero. En la segunda tomar M₀=1. Como en [C261](FRANJA_TARDIA.md#imponer-una-clase-y-una-zona-del-corte) usar t=⌈log₂ M₀⌉, h'=h−t, C=H−h', y la zona superior de longitud M₀·2^h'. Fijar

    b=⌈C/1000⌉,   L=C+b,   l=L−28,   m=⌊l/100⌋,
    J=⌈171L/50⌉,  k=J+l,   R=h'−2−k.

En la primera fila t/h tiende a 17 log₂3/4200 < 17·317/840000. Por tanto el límite de h'/l supera 4,794 pues, con a=17·317/840000,

    (1−a)/((1/5+a)·1,001) > 4,794.

En la segunda fila el límite es 24/(5·1,001)>4,794. Para l suficientemente grande esto da

    R≥0,370l,     R+J≥3,790l,     J≥3,420l.

En la primera fila R≥E+2, así que al imponer el comienzo de B251 y la clase ternaria se cumple el criterio local de [C262](AISLAMIENTO_QUINTO.md#c262--un-quinto-de-la-altura-sin-vecino). La progresión a partir de Z tiene paso M₀·3^(R+5).

### Selección conjunta de palabras

En el centro de longitud l conservar las cuatro condiciones de B251 con el nuevo m. La desviación de los pesos de los prefijos en l/1000 permite garantizar ahora peso ≥m/4 en cada ventana de m bits, ya que m/2−2l/1000≥m/4 para l grande. La pérdida de la cuarta condición por ventana se acota por 4(m+1)2^(−m/4), aún exponencialmente pequeña. Se retienen P≥c₀·2^l/(l+1) palabras de peso común.

La separación (6) se conserva porque (3/2)^171>2^100 y por tanto (3/2)^J>2^(2L). Esto implica 3^J>2^(k+1)·2^(L−4). En particular se obtienen P residuos distintos módulo 2^L en la fecha h', con la misma j elegida para todos ellos.

En la terminación de longitud L exigir, además del bloque 1101 en uno de los grupos de cuatro de los últimos b bits, que **cada ventana de m bits** tenga peso v≥m/4 y término aditivo A' tal que 3^v no divida a 4A'+2^m. Entre todas las palabras binarias, la fracción de ventanas en una posición fija que fallan por peso es a lo sumo

    2^(m/4)·(3/4)^m,

por el promedio de 2^(−v). La base es menor que uno. Para las otras ventanas vale la misma cota de divisibilidad que en el centro. Al sumar sobre L posiciones y añadir (15/16)^⌊b/4⌋ por la terminación, el número de residuos rechazados entre los 2^L posibles es o(P). Basta que los residuos obtenidos sean distintos, sin suponer que sean uniformes. Quedan al menos P/2.

### Verificación de todas las visitas

La fecha H se cubre comprobando las visitas hasta h'+L por el mismo reloj λ de B251. La primera visita de la racha inicial produce la hoja de partida. Denotar por V el valor tras los j impares que preceden a la palabra central, por X₀ el de su final y por z=J−j el largo de la segunda racha.

* En los primeros i<m pasos del centro se usa (8) desde y=T^R x. Con a lo sumo 1+m pares, 3^(R+1)>4·2^(1+m) para l grande. El margen en (10) es R−2,341(1+m)−O(1). En las restantes posiciones centrales el exponente e de (4) es menor que m por la ventana. Queda al menos R+j−0,359l−m−O(1)≥0,001l−O(1) de margen en base 3/2. El valor X₀ sigue teniendo ν₃(X₀+1)=1 por la terminación 1100. Los impares consecutivos añadidos no aportan visitas.
* En las posiciones a≥m de la terminación de longitud L hay una ventana protegida completa y e<m. Incluso usando sólo TᵃX≥X/2^a desde X=T^h' x, el margen es R+J−0,359l−1,710L−m−O(1), que crece linealmente.
* Para a<m y z≥l/100 prolongar la racha final hasta el primer par, si aparece. Con r≥z impares se tiene 3^(r+1)>4·2^m para l grande. La excepción a dos pasos de ese par devuelve por (11) al menos (X₀+1)/3 para s+1. En los demás casos (10) deja R+J−0,359l−2,341m−O(1).
* Para a<m y z<l/100 se tiene j≥3,410l y R+j≥3,780l. Usar [el cálculo desde V](RELOJ_SEIS_QUINTOS.md#8-si-z064l) que acota el término aditivo combinado por una constante por 3^(z+v)2^(l+a−v), con v el peso de esas a fechas. Las condiciones j≥2,86l y a≤l+28 de ese cálculo se satisfacen. El margen es al menos R+j−0,359l−0,631l−2,341m−O(1).

Todos los márgenes crecen linealmente y sólo intervienen constantes absolutas en las pérdidas acotadas. Como en [el recuento anterior](RELOJ_SEIS_QUINTOS.md#9-recuento), el término b absorbe la pérdida de un factor lineal, dando al menos 2^(h/5) y 2^(5h/24) respectivamente. [PlazosConjuntos](PlazosConjuntos.lean) comprueba la desigualdad de separación y los márgenes aritméticos. [Axiomas](evidencia_lean_plazos_conjuntos.txt). La selección, la protección de visitas y la conclusión asintótica son pruebas escritas.

## A253 · Contraste a 36000 y 60000 cifras de altura

[Construcción](control_plazos_conjuntos.py) · [Ventanas y visitas](control_seis_quintos.py) · [Índices hexadecimales](origenes_plazos_conjuntos_20261217.txt) · [Segundo cálculo](contraste_seis_quintos.py) · [Evidencia](evidencia_plazos_conjuntos.txt)

Se construyen dos índices por fila y altura, con c=5 y buscando la posición j desde ambos extremos. La última pareja de columnas muestra el número de posiciones del reloj de pares a plazo H. En los ocho casos el código mínimo es el de partida. La columna E se controla por divisibilidad, color y plazo de la proposición local, sin enumerar todos los vecinos.

| h | H | E impuesto | j=0 | j=J |
|---:|---:|---:|---:|---:|
| 36000 | 43205 | 60 | 2137 | 2161 |
| 36000 | 43505 | — | 2147 | 2164 |
| 60000 | 72005 | 100 | 3608 | 3563 |
| 60000 | 72505 | — | 3576 | 3603 |

En las filas de evidencia «origen» y «pares» el segundo número tras la altura es H−⌊6h/5⌋. Los índices están seleccionados por éxito. Las alturas de la tabla permiten contrastar testigos individuales, sin presuponer que las cotas asintóticas del recuento ya se hayan alcanzado.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_plazos_conjuntos.py --alturas 36000 60000 --adicional 5 --semilla 263 --intentos 500 --origenes "$R/indices" > "$R/control"
cmp "$R/indices" origenes_plazos_conjuntos_20261217.txt
python3 -B contraste_seis_quintos.py --origenes "$R/indices" >> "$R/control"
cmp "$R/control" evidencia_plazos_conjuntos.txt
```

Compilar PlazosConjuntos con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
