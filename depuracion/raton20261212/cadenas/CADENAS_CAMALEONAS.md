# Camaleonas · Cuánto puede durar una cadena de imitaciones

[Camaleonas](../CAMALEONAS.md) · [Cota por parejas](DuracionCopia.lean) · [Cota por familias](ProductoCopia.lean) · [Un millón de pasos](MillonCopia.lean) · [Verificación](comprobar_cadenas.sh)

**Para un origen positivo fijo, cubrir j pasos con los tres fantasmas exige al menos 3,8785 ln j menos una constante que depende del origen.** Se admite cualquier número de cambios, incluso cambiar de fase dentro de un mismo fantasma. No se exige descenso ni cierre de la órbita. Las dos desigualdades finitas y el ejemplo siguiente están en Lean sin abc, LBH, Rhin ni verificación previa de Collatz.

| Si 0<x<2^1000 y j≥1000000 | Tramos necesarios como mínimo | Cortes interiores como mínimo |
|---|---:|---:|
| Cualquiera de las quince fases | 20 | 19 |
| Sólo fases de −5 y −17 | 34 | 33 |
| Sólo fases de −17 | 213 | 212 |

[MillonCopia](MillonCopia.lean) prueba estas condiciones para todo x del intervalo. No se afirma que se alcancen. Los enteros 1000 y 1000000 se eligieron para ilustrar cómo usar las cotas sin conocer la trayectoria.

La [agrupación de tramos](GRUPOS_CAMALEONAS.md) mejora la tasa de crecimiento para j grande. La mejora usa Evertse con una constante sin calcular. Las cifras anteriores siguen siendo explícitas.

## Qué se cuenta

El atajo T divide entre dos en los pares y toma (3x+1)/2 en los impares. Se siguen contando entradas si se alcanza el 1. En el intervalo de índices 0,…,j−1 desde x, un tramo no vacío copia las paridades de una órbita negativa desde una de estas fases, expresadas por su magnitud g con signo negativo implícito.

| Ciclo | Valores de g en el orden de T | Impares por vuelta |
|---|---|---:|
| −1 | 1 | 1/1 |
| −5 | 5, 7, 10 | 2/3 |
| −17 | 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34 | 7/11 |

Una cobertura es una partición en m tramos consecutivos, con una fase de entrada para cada tramo. Se puede cortar antes del primer error. La palabra vacía admite cero tramos. Los límites valen para toda cobertura y, en particular, para la de menor número de tramos. Son deterministas. No se promedian fases ni se supone independencia entre los cortes.

## Dos cotas que se pueden usar juntas

Ponemos α=log₂ 3, H(x)=log₂(x+136), R=2α²/3≈1,67473742. Si se permiten a lo sumo m tramos, [longitud_cadenas](DuracionCopia.lean) da

    j ≤ (7 R^⌊m/2⌋ − 6) (H(x)+14).                                (1)

Si se conocen los números a, b, c de tramos de −1, −5, −17 respectivamente, [duracion_por_familia](ProductoCopia.lean) da

    P = α^a (2α/3)^b (7α/11)^c,
    j ≤ 120 (P−1) (H(x)+600).                                     (2)

La primera fórmula equivale a exigir

    m ≥ 2 ⌈ log_R ((j/(H(x)+14)+6)/7) ⌉.

Como m es un entero no negativo, se toma además m≥0. Para x fijo se obtiene m≥2 ln j/ln R−Oₓ(1). La constante 2/ln R es aproximadamente 3,87855. La deducción logarítmica es escrita. Lean prueba (1) y (2). Si cada tramo inicia una fase de −17, el factor por tramo en (2) es apenas 7α/11≈1,00861. Para una mezcla arbitraria puede convenir (1), cuyo factor por tramo en el exponente es √R≈1,29412.

## Qué pasa en un corte

Sean z la entrada positiva de un tramo, l su longitud, q el número de impares y −g su referencia inicial. Escribimos y=Tˡ(z) y −g′=Tˡ(−g). Por [la identidad de bloque](../CambiosFantasma.lean),

    2^l (y+g′)=3^q (z+g).

Esto implica 2^l∣(z+g), de modo que l≤H(z). En la salida se mide otra vez H(y), independientemente de cuál sea la próxima fase. Se tienen los siguientes controles.

1. Siempre T(z)+136≤3(z+136)/2. Luego H(y)≤H(z)+(α−1)l≤α H(z).
2. Para g≠1 se cumple 3q≤2l+5. Si g>10 se cumple también 11q≤7l+21. [BloqueCopia](BloqueCopia.lean) y [TasasCopia](TasasCopia.lean) comprueban los prefijos desde las quince fases y prolongan por vueltas completas.
3. Cuando y>136, de y+136≤2y y de la identidad se deduce H(y)≤H(z)+1+αq−l. Si y≤136, basta H(y)≤H(z)+1. Por tanto si a≥1 y αq≤a l+b con b≥0, entonces H(y)≤a H(z)+1+b. Esto se formaliza en [AlturaCopia](AlturaCopia.lean).

Para g≠1 podemos tomar a=2α/3 y b=3. Para g>10 podemos tomar a=7α/11 y b=4.

## Por qué conviene mirar dos tramos

Si ambos copian a −1, su unión también lo copia. En otro caso al menos uno tiene el factor 2α/3 y el otro admite α. Su longitud conjunta es a lo sumo H(z)+αH(z)≤3H(z). Para su salida w, el coste aditivo en la altura es a lo sumo 4α. Como R≥3/2 y α≤8/5, se obtiene

    B(w) ≤ R B(z),    B(z)=H(z)+14.

[La prueba por parejas](ParejaCopia.lean) cubre los dos órdenes y la unión de copias de −1. Para k parejas, la suma de las longitudes está acotada por 3B(x)(1+R+…+R^(k−1)). Si queda un tramo suelto al final, aporta como máximo R^k B(x). Como 3/(R−1)≤6 resulta (1).

Para (2), el multiplicador A de cada tramo según su familia es α, 2α/3 o 7α/11. En todos los casos H(y)≤A H(z)+5 y A≥1+1/120. Así H(y)+600≤A(H(z)+600). Cada tramo mide a lo sumo 120(A−1)(H(z)+600). Al sumar con los multiplicadores precedentes se usa la identidad

    (A₁−1)+A₁(A₂−1)+…+A₁⋯Aₘ₋₁(Aₘ−1)=P−1.

## Alcance para el Ratón

En el ejemplo se usa H(x)≤1001 y α≤1,58497. La cuenta con fracciones da a lo sumo 730323 entradas con 19 tramos sin restricción, 991617 con 33 sin −1 y 992474 con 212 de −17. El certificado de Lean redondea por exceso lo suficiente para excluir el millón.

Para una [primera bajada](../CUENTA_CAMALEONAS.md#la-constante-de-descenso) la desigualdad j<352m es mucho más fuerte cuando j crece. Para un número fijo de tramos, el [argumento por Evertse](../PRECIO_DE_LAS_IMITACIONES.md) da un mejor exponente asintótico respecto de x, con constante no explícita. Aquí se controla también el caso de un número creciente de tramos antes de cualquier bajada. Falta excluir que una órbita crezca mientras cambia de referencia con suficiente frecuencia. La cota logarítmica por sí sola deja abierta esa posibilidad.

## Reproducción y controles

Desde esta carpeta, con Lean 4.32.2 y Mathlib ya preparada en el proyecto Gao, se puede ejecutar el [control de enteros](control_cadenas.py) o la comprobación completa.

    python3 -B control_cadenas.py --longitud 11
    sh comprobar_cadenas.sh

El [script](comprobar_cadenas.sh) compila [BandasLog](../ciclos/BandasLog.lean) y siete módulos nuevos. Por defecto [extraer_base.py](extraer_base.py) copia a un archivo temporal sólo las declaraciones que necesita de Salidas, PuenteFases, TresUnos, CambiosFantasma, PrecioFantasma y CuentaCamaleonas. Una segunda modalidad acepta como primer argumento la carpeta de paquetes de Lake y como segundo una carpeta con CuentaCamaleonas.olean completo y sus dependencias. Ambas modalidades se comprobaron y reprodujeron las [18 consultas de axiomas](axiomas_cadenas.txt) y la [evidencia numérica](evidencia_cadenas.txt), sin `sorryAx`. El modo reducido tardó 30,53 s y el completo con sus importaciones previas 30,07 s. Los máximos residentes por proceso fueron 2632992 y 2708764 KiB. El repaso adicional de los siete módulos con `leanchecker` y un hilo duró 27,18 s. Utiliza el mismo núcleo de Lean.

El control obtiene las quince fases iterando T en enteros negativos. Para 1≤x≤2048 y once entradas recorre todos los finales de tramo y fases de entrada válidos. Cuenta por programación dinámica 16492674416640 guiones y 307215 tramos válidos. El total de guiones se contrasta con 15·16^10, pues hay quince referencias para el primer sitio y en cada frontera se puede continuar o elegir una de las quince. Cada guion determina una sola palabra y ésta una clase módulo 2^11. Se minimizan por separado el número de tramos y el producto de tasas con límites inferiores racionales. Se cotejan la palabra vacía, los 17 tramos del 27 en 70 pasos y 60 copias largas. La prueba finita de Python tardó 3,84 s con 12900 KiB de máximo residente.
