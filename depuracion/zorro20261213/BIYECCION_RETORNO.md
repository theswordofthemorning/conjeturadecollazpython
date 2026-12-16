# Ratón, Leonas, Cigarras y Vicuñas · Primer regreso a dos módulo nueve

16 de diciembre de 2026 · C76, B67 y A66 · [Reloj](RELOJ_FUENTE.md) · [Aplicación](APOYO_OMITIDO.md) · [Evidencia](evidencia_reloj_fuente.txt)

## Las tres ramas

Sea T(a)=a/2 en pares positivos y (3a+1)/2 en impares positivos. Se continúa tras 1. Escribir xₗ=9l+2, l≥0. Para l≢2 módulo 4 existe una primera fecha positiva t tal que Tᵗ(xₗ)=xⱼ. **La aplicación l↦j restringida a ese dominio es una biyección sobre todos los índices j≥0.**

| l | j | t |
|---|---|---|
| 4u | 3u | 2 |
| 8u+3 | 3u+1 | 3 |
| l≡1,5,7 módulo 8 y s=3l | 3n+2 | d+4 |
| l≡1,5,7 módulo 8 y s=6l+1 | 3n+2 | d+3 |

En las dos últimas filas s es el [terminal distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal), F(s)=36n+27 y d=ν₂(s+1)−2. Las dos filas juntas forman la tercera rama. La restricción del dominio importa. Por ejemplo x₂=20 sí regresa a x₀=2 en cinco pasos y x₀ también regresa a x₀. La biyección no afirma nada sobre la terminación de cadenas de regresos.

La [identidad de etiquetas](ETIQUETAS_REGRESO.md) da un uso del regreso en la red. Al incluir los índices restantes se obtiene el [recuento completo de antecedentes](REGRESO_TOTAL.md) y se identifica la [segunda biyección](ORDEN_REGRESO.md#los-dos-menores).

## Prueba y fórmula inversa

Poner xₗ+1=2ʳu, con u impar, G=3ʳu. Después de r pasos impares el valor es G−1. Uno más da (G−1)/2, y en el paso r+2 se obtiene z con 4z+1 igual a G si G≡1 módulo 4 o a 3G si G≡3 módulo 4. No hay regreso anterior. Para 1≤i≤r, Tⁱ(xₗ)+1 es múltiplo de 9 porque 3 divide a u. Para i=r+1, el doble del valor más uno es múltiplo de 3.

En l=4u′ o l=8u′+3 se sustituyen r=0 o 1. En s=3l se obtiene r=d+2, G=3F(s). En s=6l+1 se obtiene r=d+1, G=F(s). En ambas ramas 4z+1=3F(s)=108n+81, de donde z=27n+20=x₃ₙ₊₂. [RetornoElegido](RetornoElegido.lean) certifica la primera fecha y [BiyeccionRetorno](BiyeccionRetorno.lean) prueba la existencia y unicidad en ambas direcciones.

El resto de j módulo 3 determina la rama. En j=3n+2 basta factorizar 36n+27=3ᴿv con 3∤v. Se recupera s=2ᴿv−1 y después l=s/3 o (s−1)/6 según s≡3 o 7 módulo 12. La [biyección de las fuentes](GRAFO_TERMINALES.md#por-qué-hay-una-sola-fuente) garantiza la validez y unicidad.

## Regreso a un lado derecho

Cada yₘ=x₉ₘ₊₂ tiene un antecedente único en el dominio indicado. Es un índice distinguido de la tercera rama con n=3m. Si 4m+1=3ᵉu con 3∤u, entonces

    d=e+1,    s+1=2^(e+3) u.

La conexión por huellas se obtiene antes del regreso. A fecha d se alcanza c=24n+17 desde xₗ. D lleva a w=18n+13=54m+13. A fecha cero desde yₘ se llega al mismo w por R. [AntecedenteOmitido.cruce e inversa](AntecedenteOmitido.lean) dan ambas afirmaciones. Para usar el enlace en la red acotada se requiere que ambos códigos estén admitidos.

## La clase derecha tres módulo ocho

Si k≡3 módulo 8, tomar l=9k+2. Se cumple l≡5 módulo 8 y 8 divide a s+1 en cualquiera de las dos presentaciones. Así d≥1 y 27 divide a 36n+27, luego n=3b. El primer regreso de yₖ a dos módulo nueve es otro yᵦ. Hay dos posibilidades.

- Para d=1 se cumple s=3l, 32b+1=27k, k≡19 módulo 32 y b<k. Recíprocamente, cada k=32t+19 da b=27t+16 en cinco pasos.
- Para d≥2 vale 64b≥81k+5, así que b>k. En efecto, s+1≥27k+7, y al poner e=d−1≥1 se tiene 3(s+1)=3·2^(e+3)u≤16·3ᵉu=16(4b+1).

[RetornoTres](RetornoTres.lean) certifica la dicotomía. La familia descendente ya figuraba en [dos pasos tras la racha](SALIDA_RACHA.md#las-tres-familias). Aquí se determina el regreso aun si aumenta el índice. Además, cuando H≥D(h) y el código elegido de yₖ queda pendiente, la rama descendente obliga a perder un apoyo. El regreso a yᵦ con b<k ya está conectado por huellas y por tanto b debe ser un índice omitido. El [conteo por código](APOYO_OMITIDO.md#conteo-por-código) distingue un retorno propio de cualquier otro apoyo de la componente.
