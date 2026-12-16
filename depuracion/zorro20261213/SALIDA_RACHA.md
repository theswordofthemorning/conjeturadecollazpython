# Ratón, Leonas, Cigarras y Vicuñas · Dos pasos tras la racha de y

16 de diciembre de 2026 · [Racha interior](RACHA_INTERIOR.md) · [Criterio e inducción](CONSULTA_SALIDA.md) · [Familias en Lean](FamiliasSalida.lean) · [Evidencia](evidencia_salida_racha.txt)

**En el paso s+2 hay una entrada inmediata exactamente para k≡19 módulo 32. Si el visitante ya ha dado pasos y su predecesor es distinto, lleva al menos 11 o 17 pasos más que y, según la rama.** Ambos bordes son exactos para cada longitud admisible de la racha.

## Dos relojes

Usar T(n)=n/2 en pares y T(n)=(3n+1)/2 en impares positivos. Se sigue iterando tras 1. Para k>0 poner x=9k+2, y=81k+20. El visitante A es xₗ=9l+2 con 0≤l≤k o yₗ=81l+20 con 0≤l<k. La elección A=x incluye la reunión directa de la pareja. Escribir

    y+1=2ˢv,   v impar,   F=3ˢv,   b=T^(s+1)(y),   z=T^(s+2)(y).

F es impar y divisible por 3. Los primeros s pasos de y parten de impares y Tˢ(y)=F−1. Así 2b+1=F. Si F≡1 módulo 4, b es par y 4z+1=F. Si F≡3 módulo 4, b es impar y 4z+1=3F.

Se estudian las igualdades Tʲ(A)=z con j=0 o T^(j−1)(A)≠b. Ésta es la condición [Otro](DosTrasRacha.lean). Toda primera coincidencia en s+2 la satisface. La condición permite una coincidencia anterior con otro visitante o con otro desfase.

## Las tres familias

El parámetro u recorre los enteros no negativos. En las dos últimas filas se exige además el resto de F indicado. Se da el visitante completo, siempre A=yₗ.

| Reloj j | F módulo 4 | k | l |
|---|---:|---|---|
| 0 | 1, s=3 | 19+32u | 16+27u |
| s+13 | 1, s≥1 | 849+4374u | 795+4096u |
| s+19 | 3 | 153786+177147u | 113787+131072u |

Para j=0 sólo cabe la primera fila. Para j>0 se exige j≥s+13 en la rama 1 y j≥s+19 en la rama 3. La tabla caracteriza la igualdad en la cota de la rama correspondiente. En s=0 la rama 1 no admite entrada. En cambio para s=0, F≡3, el caso k=153786 alcanza z=9342515 con A=9216767 en j=19. Para k=849 se tiene s=1 y A=64415 llega en j=14 a z=25796.

**Disponibilidad en cada longitud.** Si k=r+Mu es una de las dos últimas filas y f el resto pedido, basta resolver

    81Mu ≡ 2ˢ(f·3ˢ mod 4) − 81r − 21    módulo 2^(s+2).

Así v es impar y 3ˢv≡f módulo 4. El máximo común divisor de 81M y el módulo es 2 en la segunda fila y 1 en la tercera. En la segunda el término derecho es par para todo s≥1. Esto da infinitos parámetros en cada caso. Este argumento de existencia por congruencias es escrito. Lean certifica la clasificación y la recíproca con la condición sobre F. El [control por enteros](control_salida_racha.py) construye ejemplos hasta s=100.

## Los dos pasos forzados

Si j=0, la comparación de alturas y A≡2 módulo 9 descartan A=xₗ. En efecto 4A+1≥F≥y+1 y 4x+1<y+1. La rama 3 obligaría a 4A+1=3F, imposible por tamaño para s≥1 y por el resto de 4yₗ+1 módulo 81 para s=0. En la rama 1, s≥4 daría F≥(3/2)⁴(y+1)>4y+1. Para s=0,1,2,3 imponer 2ˢ(4A+1)=3ˢ(y+1) con A=yₗ deja s=3 y 32l+1=27k. Se obtiene la primera fila. [RamasSalida](RamasSalida.lean) también prueba k≡19 módulo 32 si y sólo si s=3 y F≡1 módulo 4, y verifica la llegada en cinco pasos.

Para j>0, a=T^(j−1)(A) debe ser la otra preimagen de z. Se obtiene 3(2a+1)=F en la rama 1 y 2a+1=3F en la rama 3. Si s=0 en la primera, 2a+1=27k+7 y a sería múltiplo de 3. Ninguna órbita desde A visita un múltiplo de 3. Si s≥1, F es múltiplo de 9. En ambas ramas restantes a≡1 módulo 3, de modo que a≠A y su única preimagen es 2a. Así [PredecesorSalida](PredecesorSalida.lean) da j=n+2 y las siguientes equivalencias.

| f | i | B=2ⁱv | Tⁿ(A)+1=3ⁱv |
|---|---|---|---|
| 1 | s−1 | (y+1)/2=81t+51, k=2t+1 | F/3 |
| 3 | s+1 | 2(y+1)=162k+42 | 3F |

## Comparación de alturas

Siempre A+1<81k≤2(B−1). [BaseSalida](BaseSalida.lean) prueba n≥i. Si i≥n+2, la cota 2ⁿ(Tⁿ(A)+1)≤3ⁿ(A+1) implica A+1≥(3/2)^(i−n)B>2B. Si i=n+1, la [inversión de la racha](MoldeFino.lean) da A+m=3ʷN con N=3·2ⁿv=3B/2 y 1≤m≤2ʷ. Para w≥1 resulta A≥3(N−1)>2B−1. Para w=0 se tiene A+1=N divisible por 9, imposible.

Poner d=n−i. Invertir ahora los i pasos desde el valor prescrito para Tⁿ(A) da

    Tᵈ(A)+m=3ʷB,     1≤m≤2ʷ,     2ᵈ·3ʷ<2·3ᵈ.

La desigualdad se sigue de Tᵈ(A)≥3ʷ(B−1) y de la misma cota de altura. Hasta d=22 resulta w≤8. Los valores posibles de m para w≤5 se restringen con [la lista anterior](RACHA_INTERIOR.md#prueba-de-las-cotas).

El [árbol inverso](CONSULTA_SALIDA.md#árbol-inverso) sólo deja una hoja cuando se pide d≤12 en la rama 1 o d≤16 en la rama 3. En las dos se tiene w=0, m=1. Las ecuaciones son

    d=12,   331776t+204800=2187A+2219,
    d=16,   10616832k+2686976=177147A+189179.

En ambos casos A>x. Al sustituir A=yₗ y resolver por coprimalidad se obtienen las dos últimas filas. Comprobarlas hacia delante requiere T¹²(y₇₉₅)=34394 con siete entradas impares y T¹⁶(y₁₁₃₇₈₇)=24913373 con once. La [traslación](ProgresionesVisitante.lean) por 2¹²u y 2¹⁶·2u en el índice l da siempre Tᵈ(A)=B−1. Los i pasos de la racha y los dos finales verifican la llegada por el otro predecesor. Se han probado así cotas para todo j, pues todo posible contraejemplo caería dentro de las búsquedas cortas.

[Criterio a 24 pasos y reproducción](CONSULTA_SALIDA.md) · [Entrada en s+3](UMBRAL_TERCERO.md).
