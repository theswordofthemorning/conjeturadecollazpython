# Cuándo deben coincidir los relojes después de la subida

[Problema de Mersenne](PRUEBA_MERSENNE.md) · [Sincronía en Lean](RelojesMersenne.lean) · [Clasificación en Lean](CatorceMersenne.lean) · [Control](control_catorce.py) · [Datos](evidencia_catorce.txt)

## Relojes independientes

Usamos T(n)=n/2 para los pares y (3n+1)/2 para los impares. Partimos de Z_B=3^B−1 y Z_C=3^C−1 para B,C enteros positivos. Se admite el paso cero. Los tiempos se cuentan desde Z, después de los B y C pasos iniciales de los Mersenne correspondientes.

**Si Tⁱ(Z_B)=Tʲ(Z_C) y max(i,j)≤min(B,C), entonces i=j.** Por tanto, para L≤min(B,C), la existencia de un encuentro con ambos relojes ≤L equivale a la sola igualdad Tᴸ(Z_B)=Tᴸ(Z_C). Una vez reunidos en el mismo paso, se puede avanzar hasta L. El ejemplo T⁰(Z₁)=T²(Z₂)=2 impide ampliar el plazo general en una unidad.

**Prueba.** Supongamos i<j, pongamos w=j−i y llamemos y al valor común. Por la [identidad afín](BarreraMersenne.lean) existen q≥B, p≥C y e,f≥0 con

    2^i y+1 = 3^q+e,        e+2^i ≤ 3^i,
    2^j y+1 = 3^p+f,        f+2^j ≤ 3^j.

Eliminar y da

    2^w 3^q + (2^w e+1) = 3^p + (f+2^w).

El primer paréntesis es positivo y estrictamente menor que 3^j porque 2^w(e+2^i)≤3^j y 2^j>1. El segundo es positivo y a lo sumo 3^j. Como ambos exponentes q,p son al menos j, los paréntesis son congruentes módulo 3^j. Son iguales, incluso considerando el posible extremo 3^j. Esto exigiría 2^w 3^q=3^p, imposible por paridad. Intercambiar los dos lados descarta j<i. [sincronia y reloj](RelojesMersenne.lean).

## El primer plazo en la pregunta de los nueves

Para el [criterio de Mersenne](PRUEBA_MERSENNE.md#cuánto-pide-el-método) se tienen C=32+2n, B=C+4, n≥0. Consideramos la pregunta concreta de reunión de Z_C y Z_B. El descenso a cualquier otro exponente menor tiene sus propios plazos.

- Para ningún n hay encuentro con ambos relojes ≤13.
- Hay encuentro con ambos relojes ≤14 **si y sólo si n≡627 o 1006 módulo 2048**. En ambos casos son 14 y 14.
- Los B correspondientes son 1290 y 2048 módulo 4096. Sus valuaciones ν₂(Z_B) son 3 y 13. El primer caso proporciona una familia de descensos posterior al límite de las divisiones iniciales. El segundo ya estaba en la [tabla del primer paso permitido](PRUEBA_MERSENNE.md#quince-clases-con-encuentro-en-el-paso-k1).

**Reducción a 2048 residuos.** Escribimos Z_C=a+2^14 t, con 0≤a<2^14. Al ser C par, a es múltiplo de ocho. Además t≥3^19 porque C≥32. Resulta Z_B=81a+80+2^14·81t. Sean b=81a+80 y s(u) el número de salidas impares de u durante 14 pasos. Al trasladar los dos prefijos se llega a

    T^14(Z_C) = T^14(a)+3^s(a) t,
    T^14(Z_B) = T^14(b)+3^(s(b)+4) t.

En las 2048 opciones, las dos constantes son menores que 3^19. Reducir módulo t obliga a igualarlas y después también a igualar los exponentes. La [tabla de Lean](RelojesMersenne.lean) certifica que las únicas posibilidades son

| a | T¹⁴(a)=T¹⁴(b) | s(a) | s(b) | T¹³(a) | T¹³(b) |
|---:|---:|---:|---:|---:|---:|
|9944|443|6|2|886|295|
|10416|155|5|1|310|103|

Las columnas del paso 13 tienen paridades opuestas. Los términos de traslado a ese paso son pares. La igualdad tampoco pudo darse antes, por la sincronía y la persistencia de una igualdad simultánea.

Finalmente 3^C=9^n 3^32. El orden de 9 módulo 2^14 es 2048. Los residuos 9945 y 10417 de 3^C se alcanzan en n=627 y n=1006, únicos en un período por [Retiro.unicos](PosicionesOnce.lean). [modulo, catorce y trece](CatorceMersenne.lean) prueban la clasificación para todo n.

## Qué queda por demostrar

El primer salto en Y(n)=27·2^54·9^n−16180 se sigue en las dos clases con relojes 68 y 68 desde Y(n) y R(Y(n)), donde R(x)=9x+2. La minimalidad certificada es desde Z. La clase n≡1006 ya estaba retirada por la inducción en B. La clase n≡627 añade una decimosexta clase disjunta de exponentes al criterio reducido. [reduces](CatorceMersenne.lean) conserva exactamente la equivalencia con la llegada a 1 para todos los Mersenne. Los demás casos quedan abiertos. Hacen falta plazos que crezcan o descensos que no dependan de un plazo fijo.

El [control directo](control_catorce.py) compara 3 767 040 parejas de relojes para 1≤C≤B≤80 y encuentra 5806 igualdades, todas simultáneas. También compara los enteros completos para 0≤n<4096 y reconstruye las dos filas por residuos. La [salida](evidencia_catorce.txt) se coteja en [comprobar_ocho.sh](comprobar_ocho.sh).

La [comparación entre alturas](COMPARAR_ALTURAS.md) clasifica la primera oportunidad para cualquier bajada y prueba una espera adicional. La [construcción de vértices](VERTICE_MERSENNE.md) consigue el encuentro de cuatro en tiempo lineal para una progresión de cada altura desde cinco.
