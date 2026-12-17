# Ratón, Leonas, Cigarras y Vicuñas · Prescribir la primera fecha

17 de diciembre de 2026 · C155, B146 y A145 · [Criterio](PRIMER_CODIGO.md) · [Evidencia](evidencia_fecha_elegida.txt)

## Resultado

**Para cada fecha natural N hay infinitos índices derechos elegidos p cuya primera hoja de código distinguido menor aparece exactamente en N.** Así, 292 es el máximo de la muestra anterior y ninguna constante sirve para todos los elegidos. Además, para h=39+54m, m≥0, hay un índice en [2ʰ,2ʰ⁺¹) sin esa bajada hasta h+3 inclusive.

Se trabaja con T(a)=a/2 en pares y (3a+1)/2 en impares positivos, prolongado tras 1. El lado derecho de índice p es x=81p+20, de código w=2p+1. Se consideran las fechas 0…H, incluidos los extremos. En cada fecha se admiten todas las bajadas P, D, R y V. Para cada terminal s se usa el código C(s) de su [índice distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal). Escribimos D(w,H) si aparece una hoja con C(s)<w. El teorema prescribe D(w,H) ↔ N≤H. No pretende retrasar todos los encuentros en la red, ni la primera caída de T por debajo de x.

## Los parámetros

Escribir N=3k+r, con 0≤r≤2. Tomar t≥8 que satisfaga simultáneamente

    2^(r+3) · 8^k · t ≡ 7·3^r + 2^(r+1)   (mod 3^(r+3)),
    3^(2k+1) · t ≡ 1                       (mod 4^(k+16)).

Los coeficientes son invertibles en sus respectivos módulos y éstos son coprimos. Hay por tanto una progresión infinita de soluciones. Definir

    z=8^k t,    v=(4z−1)/3^r,    p=(2^(r+1) v−7)/27.

La primera congruencia hace enteros v y p. El entero v es impar. [ParametrosCodigo.parametros](ParametrosCodigo.lean) obtiene índices arbitrariamente grandes levantando primero las cifras ternarias y después las binarias.

## Antes de los bloques

El terminal de partida es s₀=54p+13=27w−14. En efecto, s₀+1=2^(r+2)v y F(s₀)=3^(r+2)v=36z−9. Se cumple s₀≡7 módulo 12 y F(s₀)≡3 módulo 4. Corresponde a l=9p+2, luego w es elegido. El [reloj propio](RELOJ_FUENTE.md) y [EntrarBloques](EntrarBloques.lean) dan

    Tʳx=24z−7,     4z+18<27w≤16z+9.

Antes de r todas las hojas son s₀. Esto incluye el caso r=0 con tramo previo vacío. Para cualquier terminal s se tiene s≤27C(s)+1. Por ello s≥27w−14 basta para descartar C(s)<w.

## Los k bloques de tres

Escribir a(z)=24z−7. En a(z) las ramas R y D dan 16z−5 y 18z−5. La primera tiene la única hoja de la [fuente](GRAFO_TERMINALES.md) z−1. Para el z inicial es s₀.

Si z=8b, la segunda rama llega al terminal 144b−5. En efecto, su sucesor entero 144b−4 se factoriza como 4(36b−1), de modo que F=9(36b−1)≡3 módulo 4. Las tres fechas siguientes satisfacen

    T a(8b)=2(144b−5),     T² a(8b)=144b−5,     T³ a(8b)=a(9b).

En la fecha intermedia par sólo cabe bajar a 144b−5 o volver por R a a(8b). En la segunda fecha ya se está en ese terminal. Para la siguiente vuelta, la rama R de a(9b) da precisamente 144b−5. El parámetro sube de 8b a 9b. La cota de partida 27w≤16z+9 sigue vigente y 27w≤144b−5+14. No puede aparecer un código menor en ninguna de las tres fechas anteriores al próximo bloque.

[El resultado por inducción](BloquesCodigo.lean) descarta todas las fechas menores que r+3k y lleva a a(9ᵏt) en esa fecha.

## Salida en la fecha prescrita

Poner m=k+16 y escribir 3^(2k+1)t=4ᵐu+1, con u positivo. D desde a(9ᵏt) lleva a

    18·9ᵏt−5 = 4ᵐ·6u+1.

Otras m bajadas D llevan a b=3ᵐ·6u+1. Como 324·3¹⁶≤4·4¹⁶ y 27ᵏ≤32ᵏ,

    18(b−1) ≤ 324·(3/4)¹⁶·(27/32)ᵏ·8ᵏt ≤ 4z.

Se deduce 18b<27w. Toda hoja s alcanzada desde b cumple C(s)≤2s/3≤2b/3<w. Se obtuvo el primer descenso de código justo en N. [SalidaBloques](SalidaBloques.lean) verifica las bajadas y las desigualdades con enteros. [FechaElegida.fecha](FechaElegida.lean) reúne los dos sentidos para todo N, todo límite inferior del índice y todo plazo H. No se necesita demostrar la llegada de los intermediarios a 1.

## Comparación con la altura

Para excluir plazos basta la primera congruencia, sin forzar la salida final. Tomar k=14+18m, r=1 y t=1. Aquí basta z≥8. Se tiene 8¹⁴≡37 y 8¹⁸≡1 módulo 81. Por tanto

    p=(16·8ᵏ−25)/81,       h=3(k−1)=39+54m,       2ʰ≤p<2ʰ⁺¹.

La exclusión se mantiene hasta la fecha anterior a 1+3k=h+4. En m=0 resulta p=868749928119 y w=1737499856239. [RetrasoCodigo.demora](RetrasoCodigo.lean) prueba el fallo hasta h+3 en toda la familia. Queda abierta la primera fecha posterior en general. La construcción no descarta que un plazo proporcional a h baste.

La [cola impar con multiplicador 17](DEMORA_LOGARITMICA.md) permite excluir cualquier margen constante sobre h.

## Control

El [cálculo independiente](control_fecha_elegida.py) usa inversas modulares, recorre T y enumera las ramas en cada fecha. Compara además la unión con el [reloj de la lista](LISTA_TERMINALES.md). Para reproducir desde esta carpeta

    python3 -B control_fecha_elegida.py --hasta 300 --cantidad 3 --retrasos 12

Las pruebas de Lean usan las dependencias de [primer código](evidencia_primer_codigo.txt) y luego los seis módulos en la tercera línea de la [evidencia](evidencia_fecha_elegida.txt). Las comprobaciones de parámetros concretos se conservan por separado de la prueba universal.
