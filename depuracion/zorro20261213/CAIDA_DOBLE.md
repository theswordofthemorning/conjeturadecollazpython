# Ratón, Leonas, Cigarras y Vicuñas · Del peso de los dos bloques al mínimo con plazo

17 de diciembre de 2026 · C144, B135 y A134 · [Barreras](DOBLE_BALOTA.md) · [Márgenes anteriores](MARGENES_CAIDA.md) · [Evidencia](evidencia_caida_doble.txt)

Para **todo entero X≥2^4194304** existen más de **X^0,8539** enteros 1<m≤X para los que cualquier camino por las cuatro bajadas y sus inversas hasta un menor debe superar X^1,12 y la primera caída estricta en T ocurre **antes de X^0,2101 pasos**. T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1.

Se reduce a la mitad el exponente del inicio explícito de [la prueba de un corte](MARGENES_CAIDA.md). El teorema finito [CaidaDoble.minima](CaidaDoble.lean) llega en Lean desde una desigualdad de binomiales y dos presupuestos de descarte a la cantidad de mínimos con plazo. Se prueban por escrito las cotas numéricas que alimentan el teorema, con los comparadores y márgenes en [MargenesDoble](MargenesDoble.lean).

## Construcción formalizada

Reservar sólo cuatro unos al principio y doce antes del evento. Para un centro de longitud n y peso w con 32n≤39w+7, la [doble barrera](DOBLE_BALOTA.md) deja al menos binom(n,w)/8 palabras. Poner i=n+16, r=w+16. Añadir los dos bits 01 y un tramo de longitud k y peso l en cualquier orden. Escribir H₀=i+2+k. Realizar todas las palabras con origen en [2^H₀,2^(H₀+1)). [AscensoDoble](AscensoDoble.lean) construye las opciones por producto y verifica la identidad de los tramos impares.

Suponer 9≤X≤M, 2^(H₀+1)≤X<4·2^H₀ y

    8·2ⁱ M ≤ 3^r X ≤ 24·2ⁱ M,     3^l·64M ≤ 2ᵏ(Y+1).

[MarcaDoble](MarcaDoble.lean) comprueba que el valor y=Tⁱ(x) está entre 2M y 48M. Hasta las doce entradas impares anteriores a y la trayectoria está bajo M por la barrera de sufijos. Se verifica y=36a+26 por las congruencias módulo 9 y 4 y la primera marca es 27a+20. Si se repitiera el índice a, la [corrección del ascenso](ALTURA_MARCAS.md) y x≡15 módulo 16 darían el mismo origen. La marca común satisface Tᵏ(27a+20)≤Y.

Por tanto, si

    8(j+c+b) ≤ binom(n,w)binom(k,l),

y se cumplen las hipótesis de [transferencia](CAIDA_MARCAS.md) con nivel Y, regreso de longitud k, pérdidas b y c y espera t+W, se obtienen al menos j mínimos Y<m≤X con una caída en fecha estrictamente menor que t+W+2+k. La variable h de CaidaDoble.Datos es H₀. El teorema formal usa enteros, sin introducir logaritmos reales.

## Parámetros para el inicio explícito

Tomar h=⌊log₂ X⌋≥2^22, M=⌊X^(28/25)⌋ y elegir

    i=⌊39h/100⌋,   r=⌈log₃(8·2ⁱM/X)⌉,   n=i−16,   w=r−16,
    k=h−3−i,       l=⌈80441k/200000⌉,
    L=⌊89887h/100000⌋,   Y=2^L−1.

Se tiene H₀=h−1. La cota inferior de r de la prueba anterior se conserva y la superior se precisa usando p=log₃ 2<665/1054,

    0,630928(i+1+0,12h) ≤ r ≤ (665/1054)(i+3+0,12(h+1))+1.

MargenesDoble.corte da n,w positivos, 32n≤39w+7 y

    1/2 < w/n ≤ 13201/16000,      80441/200000 ≤ l/k ≤ 1/2,
    6+1,12(h+1)+1,58497l < k+L.

Para la primera desigualdad estricta se usa n≥2 junto con 32n≤39w+7. La última garantiza el regreso. Los comparadores de potencias dan H₂(w/n)>0,668875 y H₂(l/k)>0,972225 por monotonía de la entropía binaria a cada lado de 1/2.

Poner H=⌊log₂ h⌋+1 y B=2^(0,8539h). Ahora 2^22 H≤23h pues 23+t≤23·2^t para enteros t≥0. MargenesDoble.cuenta garantiza

    0,668875n+0,972225k > 0,8539h+2H+6.

Al aplicar la cota de la moda binomial, los dos divisores cuestan como máximo 2^(2H) en conjunto. Por tanto binom(n,w)binom(k,l)>64B.

## Verificar las pérdidas

Con β₀=0,94996, W=⌈28(h+1)/25⌉+3, q=⌊pW⌋, t=2^(⌊0,2101h⌋−1), MargenesDoble.perdidas verifica desde el nuevo inicio los cuatro márgenes de [descartes](MARGENES_CAIDA.md). Se obtiene

    A(L)+2·4^L/M < B,      D(W,q)/(t−3W²−W(W+1)) < B.

Tomar b y c como las partes enteras de estos dos cocientes, entendiendo en el primero la suma completa. Así se satisfacen las desigualdades estrictas de CaidaDoble.minima. Con j=⌊6B⌋ queda 8(j+c+b)<64B. Se cumple j>X^0,8539 y t+W+2+k≤2t≤X^0,2101. La minimalidad bajo M impide llegar a un menor sin superar X^1,12.

## Verificación independiente

    python3 -B control_caida_doble.py --anchos 2097152 4194303 4194304 4194305 8388607 8388608 1099511627776 --trayectorias 1024 2048 4096 --centros 64

El [control](control_caida_doble.py) evalúa por fracciones los márgenes para toda la octava. En h=4194304 el margen de cantidad es 485833/40000 bits tras los divisores y los seis bits reservados. En los ensayos de trayectorias más cortas se toma un techo diádico y el nivel Y suficiente para el peso utilizado. Se reconstruyen 19 marcas distintas en cada ancho, verificando sus órbitas paso a paso. Estas trayectorias comprueban la construcción finita sin extrapolar el inicio declarado.

La [formalización completa](TODO_DOBLE.md) demuestra también las hipótesis aritméticas mediante la [moda ponderada](BINOMIALES_CAIDA.md) y los [presupuestos de descarte](PESO_DESCARTES.md).
