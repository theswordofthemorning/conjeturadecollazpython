# Ratón, Leonas, Cigarras y Vicuñas · Primer descenso prescrito y demora del código propio

17 de diciembre de 2026 · C266, B257 y A256 · [La primera fecha](FECHA_RED.md) · [Dos plazos](PLAZOS_CONJUNTOS.md)

[La extensión posterior](INTERVALO_RED.md) incorpora todas las fechas de 1 a 177 a este resultado.

## C266 · Las dos fechas del mismo índice

Para T positivo, a/2 en pares y (3a+1)/2 en impares incluso tras 1, fijar los lados 9k+2 y 81k+20 de índices 0≤k<2^(h+1). Se permiten todas las bajadas P,D,R,V desde cada fecha de cero al plazo elegido. El descenso en red se mide por la primera fecha común a todos los lados que permite un camino a un elegido inferior. Para el código propio se mira sólo el mínimo de las marcas de las hojas del propio lado.

**Fijar cualquier entero c≥0. Para toda altura h suficientemente grande y cada entero 178≤d≤⌊h/700⌋, hay al menos 2^(h/5) índices p≡3 módulo 8 en la franja 2^h≤p<2^(h+1) con estas propiedades simultáneas.**

* El lado x=81p+20 está aislado hasta d−1 y en d comparte directamente una hoja con el izquierdo elegido de índice (9p−3)/16<p.
* El código distinguido mínimo en las hojas propias de x sigue siendo 2p+1 hasta H=⌊6h/5⌋+c inclusive.

La cota es uniforme en d. Las familias se pueden sumar porque d es la primera fecha de descenso en red. Las condiciones de construcción son suficientes. Quedan abiertos la distribución de esa primera fecha en toda la población, los descensos a seis quintos para los demás índices y la llegada a 1. El enlace de cada ejemplo garantiza reunión con un elegido inferior. Para heredar su llegada a 1 se requiere la [hipótesis de inducción](INDUCCION_IMPARES.md).

## B257 · Continuar después de las cuatro hojas protegidas

### El comienzo fijado

Imponer la clase de [B256](FECHA_RED.md#b256--un-encuentro-entre-palabras-de-distinto-peso), con R=d−3, Q=⌊(17(d−1)+30)/7⌋+1 y M=3^Q. En fecha R+21=d+18 se llega a Z≡20 módulo 27. Se conoce toda visita hasta allí. La primera hoja s=54p+13 permanece como mínimo de tamaño. Además

    ν₃(Z+1)=1,      Z+1 ≥ (3/2)^R(x+1)/2^21 > 8(x+1) > 3(s+1).                (1)

El paso final de la palabra fue impar. La garantía de tamaño va a servir incluso si d se mantiene fijo al crecer h.

Poner t=⌈log₂ M⌉ y usar la zona superior de longitud M·2^(h−t) de [C261](FRANJA_TARDIA.md#imponer-una-clase-y-una-zona-del-corte). Al restringir p a la clase escogida, los índices tienen paso M·2^(d+18) y quedan exactamente 2^G posibilidades, con G=h−t−d−18. Por las siete entradas impares del bloque, los valores de Z tienen paso M·3^(R+11), impar.

### La racha que sigue al encuentro

Usar la [selección de ventanas](PLAZOS_CONJUNTOS.md#b254--filtrar-ventanas-también-en-la-terminación), con los siguientes parámetros.

    C=⌊h/5⌋+c+t,   b=⌈C/1000⌉,   L=C+b,   l=L−28,   m=⌊l/100⌋,
    J=⌈171L/50⌉,   k=J+l,        P=G−k.

Se tiene 7Q≤17d+20, 200t≤317Q+200 y 700d≤h. Para h suficientemente grande uniformemente en d, G/l≥4,794. Por ejemplo, para este margen aritmético basta h≥10^6(1+c). De ahí P≥0,370l y P+J≥3,790l. [FechaConjunta](FechaConjunta.lean) verifica el presupuesto y la cota de crecimiento. [Axiomas](evidencia_lean_fecha_conjunta.txt). El umbral para el presupuesto no es un umbral para la prueba de cardinalidad.

Exigir P pasos impares desde Z. Esto cuesta exactamente P bits pues el paso de la progresión es impar. Quedan 2^k posibilidades para el valor tras esos pasos, con paso impar M·3^(R+11+P). La separación de B254 se aplica ahora a ese comienzo. Se elige j entre 0 y J y se trazan j unos, la palabra central de longitud l y J−j unos. La fecha obtenida es

    R+21+P+J+l = h−t,      (h−t)+C=H.

Se mantienen distintos los residuos finales de la selección módulo 2^L. Se conservan las ventanas protegidas en el centro y la terminación y el bloque 1101 a partir de H como en B254.

### El borde de dos pasos

Hace falta verificar el paso de Z al centro, pues ahora el comienzo en Z puede estar mucho más cerca de x en número de fechas. Escribir ρ=3/2. No se produce ninguna visita a 20 módulo 27 durante los P+j impares posteriores a Z. Después de a≥1 de ellos el valor más uno tiene orden ternario a+1≥2. Sea V el par al inicio del centro. Entonces

    V+1=ρ^(P+j)(Z+1),     ν₃(V+1)=P+j+1.

Para cada prefijo central de i<m pasos aplicar [las ecuaciones (8) a (11)](RELOJ_SEIS_QUINTOS.md#5-el-cálculo-desde-el-comienzo-de-una-racha-par) desde V. Si i≠2, no hay cancelación y 3^(P+j+1)>4·2^m para l grande. Queda margen P+j−2,341m−O(1) en base ρ. Si i=2 y hay visita, la hoja correspondiente más uno es (Z+1)2^v/3, siendo v el peso de esos dos pasos. Por (1) supera s+1 incluso para v=0.

En las posiciones centrales i≥m, las ventanas dan margen P+j−0,359l−m−O(1). A partir del final del centro se usan directamente [los tres casos de B254](PLAZOS_CONJUNTOS.md#verificación-de-todas-las-visitas) con P en lugar del largo inicial. Se cumplen los mismos márgenes y la última ventana cubre todas las hojas del plazo H. Así todas las hojas propias hasta H son al menos s.

El [recuento por terminaciones](PLAZOS_CONJUNTOS.md#selección-conjunta-de-palabras) deja al menos una constante positiva por 2^l/(l+1). Como C≥⌊h/5⌋ y b≥C/1000, esto supera 2^(h/5) uniformemente en d para h suficientemente grande. La construcción modular, la protección de visitas y el recuento son argumentos escritos.

## A256 · Comprobación de los dos plazos sobre cada origen

[Construcción](control_fecha_conjunta.py) · [Índices](origenes_fecha_conjunta_20261217.txt) · [Reloj independiente](contraste_seis_quintos.py) · [Evidencia](evidencia_fecha_conjunta.txt)

| h | Primera fecha de la red | Posición j | H | Último plazo comprobado | Posiciones del reloj en ese plazo |
|---:|---:|---:|---:|---:|---:|
| 42000 | 178 | J | 50405 | 50405 | 2661 |
| 126000 | 180 | 0 | 151205 | 151213 | 7499 |

En ambos casos se selecciona un testigo por terminación. Se comprueban las congruencias de exclusión, los dos participantes del encuentro, la trayectoria física completa hasta el cierre y cada visita con su valoración y descenso por R. Por separado se reconstruyen los códigos por el reloj de pares. En la segunda fila la fecha 180 es exactamente ⌊h/700⌋. La primera fila está fuera del intervalo garantizado por la prueba asintótica. Para ambas se usan los controles individuales. En d−1 la ausencia de cualquier otro visitante se deduce de las condiciones locales de [C264](SEGUNDA_HOJA.md), sin barrer una franja de ese tamaño.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_fecha_conjunta.py --caso 42000 178 1 --caso 126000 180 0 --adicional 5 --semilla 266 --intentos 200 --origenes "$R/indices" > "$R/control"
cmp "$R/indices" origenes_fecha_conjunta_20261217.txt
python3 -B contraste_seis_quintos.py --origenes "$R/indices" >> "$R/control"
cmp "$R/control" evidencia_fecha_conjunta.txt
```

Compilar FechaConjunta con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
