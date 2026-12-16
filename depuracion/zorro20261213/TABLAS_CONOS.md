# Ratón y Leonas · Tablas enteras para los conos de visitantes

16 de diciembre de 2026 · [Inducción y enunciado](CONOS_UNIFORMES.md) · [Búsqueda](iterar_conos.cpp) · [Verificación](comprobar_conos.py) · [Factores en Lean](PesosConos.lean) · [Evidencia](evidencia_conos.txt)

El sistema de desigualdades procede de [Krasikov y Lagarias, §2](https://www.impan.pl/shop/en/publication/transaction/download/product/81918#page=5). Su [teorema 6.1](https://www.impan.pl/shop/en/publication/transaction/download/product/81918#page=18) usa k=11 para el exponente 0,84. Hay antecedentes computacionales posteriores. El [registro de msharpe248](https://github.com/msharpe248/collatz/blob/main/analysis/KL_RECORD.md) da 0,895 en k=17. Un [anuncio de agosto de 2026](https://www.reddit.com/r/Collatz/comments/1vxfb7x/certified_improvement_of_the_krasikovlagarias/) remite a [un depósito en Zenodo](https://doi.org/10.5281/zenodo.21728792) para 0,9145 en k=20. No se verificó ese depósito. Aquí se generaron los vectores desde una constante y se comprobaron localmente. No se reivindica prioridad.

## Qué certifican los programas

El generador representa la fila de m=3j+2 por vⱼ y usa D=2²⁴. Calcula todas las filas a partir del mismo vector anterior. La nueva entrada es la parte entera del miembro derecho de la desigualdad dividida por D, limitada por el máximo representable. Se usan 32 bits por celda salvo en k=20, donde se usan 24. Se acumula cada producto y suma en 64 bits. La saturación sólo interviene en la búsqueda. Se acepta el vector **anterior** si es estrictamente positivo y el vector nuevo lo domina en todas las posiciones en la última ronda. No hace falta que la iteración converja.

El segundo programa, en Python con NumPy, lee ese vector de enteros sin signo de 32 bits en orden de bytes de menor a mayor. Calcula los tres numeradores por bisección y potencias de enteros de precisión arbitraria. Recorre los m de cada resto módulo 9, calcula directamente 4m y la segunda antepasada y toma el mínimo sobre sus tres levantamientos. Comprueba que el tamaño, los productos, la suma y la resta caben en la aritmética con signo de 64 bits. Rechaza toda fila con diferencia negativa. Los márgenes están en unidades anteriores a la división por D.

| k | s | Filas | Mínimo del vector | Máximo K | Menor margen |
|---:|---:|---:|---:|---:|---:|
| 3 | 0,6 | 9 | 542 | 1867 | 927 252 |
| 18 | 0,90 | 129 140 163 | 145 360 | 255 932 332 | 3 030 850 220 |
| 19 | 0,907 | 387 420 489 | 133 796 | 360 459 828 | 2 024 614 090 |
| 20 | 0,91 | 1 162 261 467 | 2 127 | 8 387 342 | 62 151 264 |

La tabla de nivel 20 y la [inducción uniforme](CONOS_UNIFORMES.md#4-un-destino-cualquiera-coprimo-con-3) dan para todos los y positivos coprimos con tres y N≥43y,

    πᵧ(N) > 2127/(5·8387342) · (N/(43y))^0,91.

El margen positivo permite subir un poco el exponente. Por tanto para cada y fijo, πᵧ(N)≥N^0,91 a partir de un umbral dependiente de y. [La aplicación a la copa](UMBRAL_CONOS.md) indica qué familias se beneficiarían.

## Reproducción

Se guardan las instrucciones deterministas, los programas y las huellas SHA-256. Los vectores grandes se producen en un directorio temporal. El de k=20 ocupa 4 649 045 868 bytes. Su búsqueda usa unos 8,6 GB de RAM. El generador escribe el formato nativo de la máquina de prueba x86-64, con el byte menor primero. Para repetir sólo la comprobación pequeña basta el primer comando.

    python3 -B control_conos.py --bloque 2
    g++ -std=c++17 -Wall -Wextra -O3 iterar_conos.cpp -o "$directorio/iterar"
    "$directorio/iterar" 18 4817990 12950156 24165847 85 1048576 "$directorio/kl18.bin"
    python3 -B comprobar_conos.py --ruta "$directorio/kl18.bin" --k 18 --exponente 9/10 --bloque 100000
    "$directorio/iterar" 19 4771462 12924104 24234533 98 1048576 "$directorio/kl19.bin"
    python3 -B comprobar_conos.py --ruta "$directorio/kl19.bin" --k 19 --exponente 907/1000 --bloque 100000
    "$directorio/iterar" 20 4751659 12912955 24264030 86 16384 "$directorio/kl20.bin"
    python3 -B comprobar_conos.py --ruta "$directorio/kl20.bin" --k 20 --exponente 91/100 --bloque 100000

La primera búsqueda de k=20 con celdas de 24 bits y parada por exceso se interrumpió al superar el rango durante una iteración. La versión final limita explícitamente los valores de búsqueda y exige la comprobación sin recorte. Para k=18 y k=19 se usaron enteros de 32 bits sin alcanzar su límite. El cambio de almacenamiento no modifica esas sucesiones.

Tras compilar [ConosEscalas](ConosEscalas.lean), con el directorio temporal en LEAN_PATH, compilar por orden EntradasConos, MinimoConos, PesosConos, FilasConos, RaicesConos y UniformeConos con la opción de salida de módulos de Lean. El núcleo verifica las nueve filas pequeñas y la implicación general. También verifica los tres factores racionales de cada tabla grande. La comprobación de todas las filas de niveles 18 a 20 es un cálculo exacto externo a Lean.
