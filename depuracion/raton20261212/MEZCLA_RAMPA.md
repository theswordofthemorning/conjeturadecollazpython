# Tres visitantes de una subida seguida de divisiones

[Lean](MezclaRampa.lean) · [Inversión independiente](mezcla_rampa.py) · [Controles](evidencia_mezcla_rampa.txt) · [Divisiones intercaladas](RACHAS_FILAS.md)

En los enteros positivos usamos T(x)=x/2 si x es par (E), y T(x)=(3x+1)/2 si es impar (O). Sea P+1=2^t n y supongamos que tras t salidas O vienen e salidas E, con t≥3e. El sitio de reunión es y=(3^t n−1)/2^e. Buscamos todos los 0<A<P con Tʲ(A)=y y s≤t salidas O en esos j pasos, sin fijar j.

**Con e=0 o 1 no hay ninguno. Con e≥2 hay exactamente tres.**

| Origen A | Pasos j | Impares s |
|---|---:|---:|
| (P−1)/2 | t+e−1 | t |
| 3(P+1)/4−1 | t+e−2 | t−1 |
| P−1 | t+e | t |

Las dos primeras llegadas ya se usaban [tras la segunda división](../revision20261209/DESPUES_DE_LA_RAMPA.md). En efecto, 3^(t−1)n=4v+3 por la condición módulo 4. Los dos orígenes llegan a 4v+2 tras t−1 y t−2 impares respectivamente. Desde allí EO da 3v+2=(3^t n−1)/4 y faltan e−2 divisiones. El tercero llega al primero en una división.

En el [mapa de filas](MAPA_FAMILIAS.md), P=p+qk es el quinto sitio, q es potencia positiva de tres y 1≤p≤q. El tercer origen nunca pertenece a la misma fila de quintos sitios. Los dos primeros pertenecen si y sólo si q divide P+1, equivalente a p=q−1. La positividad basta para que su índice sea no negativo. Ocurre exactamente en las filas 64, 80, 84, 85, 88, 90, 92, 93, 94 y 95. Ninguna pertenece a X.

## Por qué la lista es completa

Para cualquier palabra de longitud j con s impares y f=j−s pares, la [identidad de las correcciones](DIVISIONES_FILAS.md#eliminar-la-cota-de-longitud) da

    3^s(A+1) ≤ 2^j Tʲ(A)+2^s,     2^j(Tʲ(A)+1) ≤ 3^s(A+2^f).

Para la primera desigualdad se usa que cada exponente aₕ≤s. Las mismas cotas se prueban por inducción en Lean. Escribimos d=t−s. El caso e=0 resulta de Tʲ(A)+1≤(3/2)^s(A+1). Para e≥1, como 2^e y+1=3^t n, la cota superior da

    (3/2)^d < 2^e,     2^f · 2^(s−e) 3^d n ≤ A+2^f.

La primera sale usando A+2^f≤2^f(A+1) y A+1<P+1. Implica d<2e por 9>8, de modo que s>e. En la segunda el factor tras 2^f es al menos dos. Entonces 2^f≤A. Sustituyendo 3^d por 2^d en el lado izquierdo se obtiene 2^(f−e)(P+1)≤2A, de donde f≤e. Ahora P+1 es múltiplo de 2^f y A<P+1. El mayor múltiplo de 2^f que no supera A+2^f es a lo sumo P+1. Esto da 3^d≤2^(d+e−f), por tanto d+2f≤2e.

Cortar los últimos e pasos del visitante. En los h=j−e primeros hay r impares y g pares. En los e últimos hay c impares. Escribir Z=Tʰ(A). Por las cotas sobre el tramo final,

    1 ≤ w = 3^(t−c)n−Z ≤ 2^(e−c).

La cota 3^r A≤2^h Z muestra que B=2^h 3^d n−A es positivo. Como A+B es múltiplo de 2^h, los primeros h pasos de A tienen las mismas paridades que los de −B. En magnitud, se aplica G(m)=m/2 si es par y (3m−1)/2 si es impar. Por inducción, Gʰ(B)=w.

### La cota que fuerza el uno

Para m>1 usar H(2)=4, H(3)=5, H(4)=8 y H(m)=2m−2 desde 5. Si G(m)>1, el cociente H(G(m))/H(m) vale al menos 3/2 en un impar y 4/9 en un par. Se comprueba por sustitución, separando los valores pequeños. El 1 es fijo. Si w>1, todos los términos anteriores superan uno y

    2·2^(e−c) ≥ H(w) ≥ 4 (3/2)^(r−2g) ≥ 4 (9/4)^(e−c).

La última desigualdad usa r=t−d−c≥2f y f=g+e−c. Es imposible. Por tanto w=1.

Ahora 2^e Tᵉ(Z)+1=3^c(Z+1). Como e≥1, Z es par. Aplicar la primera cota al tramo tras ese paso par da 3^c+1≤2·2^c. Luego c≤1 y si c=1 hacen falta e≥2 pasos. También g≤c porque f≤e. Como G nunca baja al dar un paso impar y Gʰ(B)=1, tenemos B≤2^g.

Si g=1, se fuerza c=1, f=e, d=0, h=t y B=2 por A<P. Si g=0, B=1 y c=0 daría A=P. Quedan c=1, f=e−1 y h=t−d−1. La desigualdad A+1<P+1 implica 3^d<2^(d+1), que exige d=0 o 1. Se obtienen las tres filas de la tabla.

**Alcance de la verificación.** Lean 4.32.2 comprueba la necesidad y los relojes en `MezclaRampa.visitantes`. La suficiencia y la traducción a las filas se justifican arriba. El programa recorre todas las antecesoras para 3399 casos positivos. Corta una rama en z cuando, con hasta b impares restantes, 2^b(z+1)≥3^b(P+1). Es una comprobación finita independiente. Véanse los [comandos de reproducción](RACHAS_FILAS.md#reproducción).
