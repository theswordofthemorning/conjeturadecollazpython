# Perdices. Cuánto puede durar una visita entre X y 3X

Tómese el atajo T(x)=x/2 en los pares y T(x)=(3x+1)/2 en los impares. Sea X un entero positivo. Si una trayectoria pasa L pasos seguidos dentro de [X,3X], con los L+1 valores distintos, se cumple

    L ≤ 2k,     donde k es el menor entero con 2^k > 2X.

El orden logarítmico se alcanza con enteros positivos. Por ejemplo, 214 da 11 pasos distintos dentro de [81,243]. El teorema cuenta pasos consecutivos. Una órbita puede salir y volver más tarde.

## Contar las semillas del intervalo

Para cada m≥1, considere **todas** las semillas del intervalo cuyos m primeros pasos terminan también dentro de él y cuyos puntos intermedios siguen dentro. En esa familia aparecen a lo sumo m+1 palabras de m paridades. Pueden incluirse las semillas que vuelven a un valor anterior.

1. Una salida impar que permanece en el intervalo empieza por debajo de 2X. Una salida par que permanece empieza en 2X o por encima. Al ordenar las entradas, primero están las impares y luego las pares. Al ordenar las salidas, primero están las imágenes de las entradas pares (a lo sumo 3X/2) y después las de las entradas impares (al menos (3X+1)/2). Dentro de cada bloque se conserva estrictamente el orden. Por tanto el paso es inyectivo en estas entradas y sólo rota la lista ordenada.
2. Etiquete los supervivientes por su semilla. A cada fecha j entre 0 y m su orden es el mismo orden circular. Marque en el círculo de etiquetas el corte inmediatamente anterior al primer elemento de la lista ordenada de esa fecha. Si en el paso j hay dos ramas, el bloque impar va desde el corte j hasta el corte j+1, sin incluir este último. Si hay una sola rama, todas las etiquetas comparten esa paridad. En ambos casos, entre dos cortes sucesivos del conjunto total de cortes ninguna letra de la palabra cambia. Hay a lo sumo m+1 cortes y por tanto a lo sumo m+1 palabras. Con cero o una etiqueta la cuenta es inmediata.
3. Cada palabra de k paridades identifica un único resto módulo 2^k. Es la codificación de Terras, también formalizada en el laboratorio. Elegir 2^k>2X hace distintos los restos de dos enteros distintos de [X,3X]. Por consiguiente a lo sumo k+1 semillas sobreviven k pasos. En una sola visita inyectiva de L≥k pasos hay L−k+1 semillas de ese tipo. Así L≤2k. [Ley de repetición y lemas formales](../perdices20261007/COMPLEJIDAD.md#2-la-ley-de-repetición).

## Construcción independiente que dura un número logarítmico de pasos

Fije k≥1. Ponga p=log₃2 y sⱼ=⌈jp⌉ para 0≤j≤k. Prescriba las paridades eⱼ=sⱼ₊₁−sⱼ, en {0,1}. La codificación anterior permite elegir una semilla n con esa palabra en [2k·2ᵏ,(2k+1)·2ᵏ). Para Pⱼ=3^sⱼ/2ʲ se tiene 1≤Pⱼ<3. Los Pⱼ son distintos por factorización única y todos caen en la rejilla de paso 2⁻ᵏ, igual que 3.

En xⱼ=Pⱼ n+Bⱼ, el error Bⱼ es la suma de eᵢPⱼ/(2Pᵢ₊₁) para i<j. Así 0≤Bⱼ≤3k/2. La separación entre dos términos homogéneos distintos, o entre cualquiera y 3n, es al menos n/2ᵏ≥2k. La corrección conserva la distinción de los valores y todos quedan en [n,3n). Aquí k/log₂n tiende a 1. Esto prueba el orden de magnitud óptimo a través de una sucesión de intervalos. La constante 2 de la cota superior queda sin optimizar.

## Alcance y contraste

La cota usa el tamaño real y el residuo binario del mismo entero. Controla las visitas prolongadas de una sola órbita incluso si la conjetura de Collatz fuese falsa. La [prueba para franjas más anchas](FRANJAS_CUADRATICAS.md) permite sacar una consecuencia para fugas bajo una envolvente cuadrática.

[Lean](FranjasUnaOrbita.lean) comprueba el corte de las entradas, la separación de las imágenes, el orden dentro de cada rama y la desigualdad final sobre L. El argumento circular y la construcción de la familia se dan por escrito. [Cotejo independiente](cotejar_franjas.py) · [Evidencia](evidencia_franjas.txt).
