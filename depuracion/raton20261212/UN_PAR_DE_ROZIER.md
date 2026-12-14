# Un solo par obliga a C > 1,19105 en la hipótesis de Rozier

[Certificado autónomo](CertificadoLBH.lean) · [Control con enteros](control_rozier.py) · [Salida hasta un millón](evidencia_rozier.txt) · [abc en Lean](abc/VERIFICACION_ABC.md) · [Cuatro niveles](NIVELES_DE_ROZIER.md)

**Resultado local del 13 de diciembre de 2026.** La especialización C=1 de LBH es falsa incluso con un solo término par. Un mismo origen obliga a C>1,19105. Esto deja abierta la existencia de una constante universal. La restricción sobre C requiere exactamente la normalización de Rozier sin ningún factor adicional y para todas las longitudes j≥2. Una excepción finita no fija el exponente asintótico.

El [artículo de 2017](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf) formula LBH. En [Rozier, versión 2, ecuación (5) y figura 1](https://arxiv.org/html/2306.15284v2#S2), el control con C=1 para un solo par llega hasta j=30.000. El ejemplo queda fuera de ese intervalo. No se atribuye prioridad a esta observación.

La [extensión a una cantidad fija de pares](PARES_FIJOS.md) recupera el exponente 1−ε sin abc y sigue sin dar pérdida polinómica.

## Testigo que cabe en tres enteros

Trabajamos en los enteros positivos sin detener la iteración en 1. El atajo T divide por dos si la entrada es par y envía x a (3x+1)/2 si es impar. Se cuentan las entradas de índices 0,…,j−1. Tomar

    k = 500108,    l = 143813,    j = k+l = 643921,
    A = (−3^(−k)) mod 2^l,     n = 2^k A − 1,
    B = (3^k A + 1) / 2^l.

La potencia negativa denota la inversa modular y se usa el representante entre 0 y 2^l−1. A es impar. Para 0≤i≤k se tiene T^i(n)+1=3^i 2^(k−i) A. Por tanto las primeras k entradas son impares y T^k(n) es par. Su división da T^(k+1)(n)+1=2^(l−1) B. Siguen l−1 entradas impares. Así n pertenece a N(j) y también a N(643918).

Al sustituir q=j−1 en LBH se obtiene

    n ≥ 2^j (j−1)^(j−1) / j^(j+C).

Sea R=n j j^j / [2^j (j−1)^(j−1)]. La condición equivale a R j^(C−1) ≥ 1. En el testigo de longitud 643921 se comprueban con enteros

    77659337 / 10^9 < R < 77659339 / 10^9,
    j^19105 · 77659339^100000 < (10^9)^100000 < j^19106 · 77659337^100000.

Luego el exponente necesario para ese par (j,n) está estrictamente entre 1,19105 y 1,19106. Sólo el extremo inferior se traslada a una constante universal.

### Verificación corta

Desde esta carpeta basta ejecutar `lean -j1 CertificadoLBH.lean`. No requiere Mathlib, abc, ni el barrido. En Lean 4.32.2 tardó 2,12 s con 533904 KiB de memoria residente máxima. El archivo se [extrae](generar_certificado_rozier.py) de las definiciones del laboratorio, [la prueba del patrón](CasoRozier.lean) y [la refutación](ContraejemploRozier.lean). El cálculo de A duplica la precisión modular con r ← r(2+3^k r). El núcleo comprueba las identidades finales y las desigualdades, sin depender de que ese algoritmo sea correcto en general.

`datos`, `fallan` y `margen` no dependen de axiomas. `falso` y `anterior` usan sólo propext y Quot.sound. La refutación formal se refiere a la forma entera `CotaUno`. El paso de la entropía a esa forma y la interpretación en C real están justificados por escrito arriba.

## Dos ternas con ganancia positiva

En [el teorema 4.1](https://arxiv.org/html/2306.15284v2#S4) hay dos alternativas que pueden solaparse. Para k,l positivos sean b=3^k A y c=b+1=2^l B. Por [las propiedades de μ](https://arxiv.org/html/2306.15284v2#S3), μ(bc)≤log(6klAB). En efecto, para cada potencia prima p^e su contribución es log(pe), a lo sumo log(p^e). Al multiplicar dos factores que contienen la misma prima se usa e+f≤pef. Así se obtiene la subaditividad sin exigir que A y B estén factorizados. La desigualdad **6klA<2^l** certifica μ(bc)<log c. Es una prueba directa de que (1,b,c) es un μ-hit.

| j | k | l | Cifras de c | R aproximado |
|---:|---:|---:|---:|---:|
| 59574 | 31314 | 28260 | 23438 | 1,353520719 |
| 643921 | 500108 | 143813 | 281892 | 0,077659338 |

Ambas ternas cumplen el certificado entero y en ambas falla 3j²(n+1)>2^(j+1). Para la primera se recorrieron además los 59574 pasos uno por uno. El [primer certificado](CasoRozier.lean) comprueba también la posición del par. En la segunda, el fallo de C=1 es más fuerte. Ninguna refuta el teorema 4.1. La interpretación de μ es escrita.

## Alcance del barrido

```sh
python3 -B control_rozier.py --todos 26 --un-par 1000000
```

El programa tarda 331,14 s en este equipo con 242324 KiB de memoria residente máxima. Para 2≤j≤26 calcula todos los pesos de las clases módulo 2^j a partir de T y el período anterior. El mínimo positivo de la clase cero se toma en 2^j. El cociente mínimo respecto a LBH con C=1 vale 3/2 en j=q=2, n=3. Se cotejan las posiciones con la fórmula modular de [Rozier 2019](https://arxiv.org/pdf/1805.00133#page=4).

Para un solo par se cubren las 500000499999 palabras de longitudes 2 a un millón. La fórmula anterior es necesaria y suficiente, como se ve también en [UnParRozier](UnParRozier.lean). Para longitud máxima J, al pasar de k a k+1 se divide el residuo por tres módulo 2^(J−k−1). Se elige el múltiplo del módulo que hace exacta la división. Para cada j≤J se conservan los l=j−k bits bajos.

Un fallo de la primera cota implica 3j²A≤2^(l+1). Si d=⌊log₂(j²)⌋, necesariamente l>d y los d bits altos de A en l posiciones son cero, pues 3j²>2^(d+1). Si 16^t≤j entonces d≥8t. Hay al menos t−1 bytes nulos completos inmediatamente antes de la posición de byte ⌊l/8⌋. El filtro recorre todas las alineaciones posibles y después verifica los bits restantes. Para j<256 recorre cada longitud. Quedaron 23 comparaciones directas y 11 fallos de la primera cota. Cada fallo se reconstruyó de nuevo con inversión modular independiente. Los diez pares de índices posteriores al de 59574 representan la misma terna de 281892 cifras, pues al disminuir k en i se multiplica A por 3^i y al disminuir l en h se multiplica B por 2^h. Los representantes siguen en el intervalo exigido, como se comprueba con el tamaño de A.

**Por qué el filtro cubre los fallos de C=1.** Para n≥3, de la primera cota se sigue n>2^j/(2j²) por n/(n+1)≥3/4. A su vez (1−1/j)^(j−1)≤1/2 por el binomio. Para 1 y 2 basta revisar j=2,3 por alternancia. Así sólo hay que comparar la expresión exacta en los once casos restantes. La lista contiene ocho fallos, con el primero en j=643918, k=500107 y 500108. La minimalidad en j se refiere al barrido de un solo par. Lean certifica testigos concretos y no la exhaustividad de ese barrido.
