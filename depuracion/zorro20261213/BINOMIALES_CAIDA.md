# Ratón, Leonas, Cigarras y Vicuñas · Dos binomiales por aritmética entera

17 de diciembre de 2026 · C195, B186 y A185 · [Construcción](CAIDA_DOBLE.md) · [Evidencia](evidencia_binomiales_caida.txt)

La transferencia [CaidaDoble.minima](CaidaDoble.lean) necesita una cota inferior del producto de dos binomiales. Se puede comprobar para toda la octava sin formalizar el logaritmo ni la entropía real.

## Una cota con parámetros naturales

Escribir C(n,w)=binom(n,w). Sean 0<b≤a, S=a+b, n≤2w, Sw≤na. Si

    2^t a^a b^b < S^S,      ES ≤ t(n+1),

entonces [EntropiaEntera.cota](EntropiaEntera.lean) da

    2^E b ≤ S(n+1) C(n,w).

En efecto, [la masa total](MasaBinomial.lean) de los términos C(n,j)a^j b^(n−j) vale S^n. La [comparación de vecinos](ModaBinomial.lean) da un máximo en m=⌊(n+1)a/S⌋. Como n/2≤w≤m≤n, se cumple C(n,m)≤C(n,w). Al añadir un factor b se igualan los grados y mS≤(n+1)a da

    (b a^m b^(n−m))^S ≤ (a^a b^b)^(n+1).

Multiplicando por 2^(ES) y tomando potencias en los naturales se obtiene 2^E b a^m b^(n−m)≤S^(n+1). Usar la masa máxima y cancelar el peso positivo prueba la cota. El argumento cubre n=0 y los empates entre dos modas.

## Los dos bloques

En la [octava del ascenso](CAIDA_DOBLE.md), h=⌊log₂ X⌋≥4194304, i=⌊39h/100⌋, n=i−16, k=h−3−i. Sean w,l los pesos central y de regreso. Con 32n≤39w+7, 16000w≤13201n, 80441k≤200000l y 2l≤k se usan los siguientes enteros.

| Peso al aplicar la cota | a | b | t | Exponente obtenido |
| --- | ---: | ---: | ---: | --- |
| w | 13201 | 2799 | 10702 | I=⌊10702(n+1)/16000⌋ |
| k−l | 119559 | 80441 | 194445 | J=⌊194445(k+1)/200000⌋ |

Los [comparadores de potencias](MargenesDoble.lean) verifican las dos hipótesis estrictas. Por simetría C(k,k−l)=C(k,l). Se pagan factores 8 y 4 que cubren S/b, además de los divisores n+1 y k+1.

Poner E=⌈8539h/10000⌉. Para h+1≤2^H y 4194304H≤23h, [BinomialesCaida.reserva y volumen](BinomialesCaida.lean) verifican

    2H+5+E+5 ≤ I+J,
    8(2^(E+1)+2^E+2^E) ≤ C(n,w) C(k,l).

Los sumandos entre paréntesis reservan el número de mínimos buscado y las dos [pérdidas](PESO_DESCARTES.md). El factor ocho procede de las [barreras de los dos extremos](DOBLE_BALOTA.md).

## Contraste independiente

    python3 -B control_binomiales_caida.py --hasta 80 --parametro 18 --anchos 2097152 4194303 4194304 4194305 8388608 1099511627776

El [control](control_binomiales_caida.py) compara 13851 tablas completas. En h=4194304 quedan siete bits después de las reservas indicadas. En h=2097152 faltan 29 bits con estos redondeos. El segundo dato limita el método de estimación.
