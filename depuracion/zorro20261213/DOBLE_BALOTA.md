# Ratón, Leonas, Cigarras y Vicuñas · Barreras de impares en ambos extremos

17 de diciembre de 2026 · C193, B184 y A183 · [Ascensos](ALTURA_MARCAS.md) · [Evidencia](evidencia_doble_balota.txt)

Para T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1 y con T(0)=0 en las comprobaciones por residuos, tomar las primeras n paridades de cada a+bi, 0≤i<2ⁿ, con a,b naturales y b impar. Una palabra de peso w tiene w unos. Pedir en cada prefijo **y** en cada sufijo una proporción de unos de al menos dos tercios. La condición se interpreta como 3r≥2j para cada longitud j con r unos, incluida j=0.

**Si 32n≤39w+7, al menos una octava parte de las binom(n,w) palabras cumple ambas barreras.** La prueba de la cota y su realización en las progresiones está formalizada en Lean. Se usa un recuento de balotaje con pasos +1 y −2.

## Un extremo

Escribir C(n,w)=binom(n,w) y D(n,w) para la cantidad que cumple la barrera desde la izquierda. El saldo tras j letras es 3r−2j. Por la última letra,

    D(0,w)=C(0,w),
    D(n,w)=0 si 3w<2n,
    D(n,w)=D(n−1,w−1)+D(n−1,w) en los demás casos con n>0.

La fórmula exacta es

    (w+1)D(n,w)=máx(0,3w−2n+1) C(n,w).

Basta probarla donde 3w+1≥2n. En la frontera 3w+1=2n ambos miembros son cero. Si 3w≥2n se pueden aplicar las fórmulas de los dos hijos, incluso si uno llega justo a la frontera. Al multiplicar para eliminar denominadores la identidad se reduce a (n−w)C(n,w)= (w+1)C(n,w+1) en la fila anterior con sus respectivos índices. [BalotaDensa](BalotaDensa.lean) comprueba la inducción. [CuentaDensa](CuentaDensa.lean) también ofrece la cota nD≥(3w−2n)C.

[ProductoPalabras](ProductoPalabras.lean) prueba que las opciones de bloques sucesivos se multiplican si el primero conserva su condición al trasladar el origen en múltiplos de su período. El segundo bloque se realiza en una progresión de paso impar que depende del primero. [LadoDenso](LadoDenso.lean) recorre la recurrencia, añadiendo la última letra para prefijos y la primera para sufijos. En ambos casos realiza al menos D opciones. En cada progresión se recorren todas las palabras por la biyección de paridades.

## Dos extremos

Cada familia de un extremo aporta D palabras en el mismo conjunto de C palabras, así que en la intersección hay al menos máx(0,2D−C). Cuando 32n≤39w+7 se tiene 16D≥9C por la fórmula exacta. Queda al menos C/8. [DobleBalota](DobleBalota.lean) prueba la cota para cada progresión y elige una familia sin repeticiones.

Otra construcción permite imponer pesos distintos en dos mitades. Si el primer bloque de longitud n y peso a satisface la barrera de prefijos y el segundo de longitud m y peso b la de sufijos, bastan

    2(n+m)≤3a+2b,       2(n+m)≤2a+3b.

Un prefijo que se extiende j letras en el segundo bloque contiene al menos a+máx(0,j−(m−b)) unos. La primera desigualdad cubre todas esas extensiones. La otra cubre los sufijos simétricamente. [DosLadosDensos](DosLadosDensos.lean) lo demuestra y certifica que dos bloques con ambas barreras se pueden concatenar libremente.

## Comprobación por saldos

    python3 -B control_doble_balota.py --enumerar 0 1 3 7 12 16 --tablas 0 1 12 40 64 200 1024

El [control](control_doble_balota.py) usa como segunda vía el saldo restringido al intervalo [0,3w−2n], equivalente a las dos barreras simultáneas. Se cotejan las tablas con la enumeración directa en tres progresiones por ancho. En n=16 se cuentan 1851 palabras con una barrera y 298 con ambas, sumando los pesos. Para n=1024 y w=845 la fracción que cumple ambas supera 0,33152.

El [ascenso de centro libre](CAIDA_DOBLE.md) utiliza esta intersección para producir primeras marcas distintas.
