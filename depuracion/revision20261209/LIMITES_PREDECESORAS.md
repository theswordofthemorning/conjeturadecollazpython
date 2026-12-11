# Vicuñas. Hasta dónde llega la criba de antepasados menores

Para el atajo T en enteros positivos consideramos todas las palabras de j pasos con s impares y pendiente directa 3ˢ/2ʲ>1. Para m en una clase compatible módulo 3ˢ, la palabra proporciona un antepasado menor a=(2ʲm−B)/3ˢ. La identidad afín fuerza la paridad prescrita módulo 2ʲ. Como T lleva todo entero no positivo a un entero no positivo, a es positivo para todo m positivo compatible. Esta observación descarta bordes individuales de positividad a cualquier profundidad.

## Fracción que queda aun con palabras de longitud ilimitada

Se eligen dígitos ternarios uniformes, o equivalentemente se toma primero la fracción exacta de clases a un tope fijo b de impares y luego el límite b→∞. Las cribas son crecientes. La fracción **que sigue sin tachar** está encerrada en estos intervalos exteriores:

| Población inicial | Fracción que sobrevive a todas las congruencias |
|---|---:|
| Todas las clases | 52,9829 % a 53,2578 % |
| Dentro de 1 módulo 9 | 78,5271 % a 80,5115 % |
| Dentro de 7 módulo 9 | 98,3178 % a 98,8084 % |

Los restos 2,4,5,8 módulo 9 ya quedan cubiertos a profundidad dos. Los restos 0,3,6 contienen múltiplos de tres y nunca quedan cubiertos. La [cota de visitas tardías](VISITAS_SIN_TOPE.md) permite ahora identificar estos tres límites con densidades naturales de enteros ordinarios, incluyendo a todos los antepasados menores a cualquier profundidad.

## Primera expansión inversa

Leemos la palabra desde su imagen m hacia sus antepasados. Paramos en el primer prefijo inverso con 3ˢ>2ʲ. Cada palabra expansiva contiene uno de esos primeros cruces y su congruencia está contenida en la de ese cruce. El último bit leído es impar; necesariamente 2ʲ⁻¹≥3ˢ⁻¹ y 2ʲ<3ˢ. Por tanto sólo puede aparecer j=⌊s log₂3⌋, y para ciertos s tampoco ese j sirve. Para el aditivo con lectura inversa se pasa de B a 2B+e·3ˢ al añadir el bit e (0 o 1). El resto compatible pasa de r=B/2ʲ a r+e·3ˢ/2ʲ⁺¹ módulo la potencia impar elegida.

Hasta s=16 se enumeraron todos los primeros cruces y se eliminaron solapamientos de clases ya cubiertas. Otra enumeración recorre palabras en el sentido físico, imponiendo que cada producto de un prefijo propio no vacío sea mayor que el producto completo. Esto equivale a que el sufijo propio no se haya expandido. Las clases del grado s se admiten sólo si los productos previos en la lectura inversa siguen ≤1. Sobre 3¹⁶ clases, las cubiertas dentro de 1 mod 9 son 926675 y dentro de 7 mod 9 son 55259, cada una sobre 4782969. El cotejo reproduce también la tabla anterior a s=9.

En el primer cálculo, de s=17 a 128 se mayoriza la masa nueva por la suma de las masas de primeros cruces, con multiplicidad. El recuento conserva el resto módulo 9 que queda fijado a partir del segundo impar. Se reconstruye por separado restando a todos los órdenes posibles los que ya cruzaron en un paso anterior. En efecto, si las dos primeras posiciones impares son a<b, el resto terminal es 2⁻ᵃ+3·2⁻ᵇ módulo 9. Se conocen así las multiplicidades por letra y por primera expansión.

Para grados posteriores basta una cota por rotación. Dos rotaciones distintas de la misma palabra no pueden cruzar por primera vez en su último paso: los dos arcos propios y complementarios entre los cortes tendrían producto ≤1 y su producto total sería >1. Tal palabra tampoco puede ser una repetición propia, pues el primer período ya tendría producto >1. Luego hay a lo sumo binom(j,s)/j palabras de primer cruce. Hasta s=512 se suma ese mayorante dividido por 3ˢ. Después, la desigualdad binom(j,s)≤(8/3)ʲ/(5/3)ˢ y j<8s/5 dan binom(j,s)/3ˢ≤(97/100)ˢ: se comprueba (8/3)⁸<(5·97/100)⁵. La cola posterior a 128 entera queda por debajo de 17174/10¹⁰. Se redondea hacia fuera, añadiendo la cola sin asignar una sola vez a la fracción global.

[Verificador entero por dos sentidos, resta de primeros cruces y cola racional](cola_predecesoras.py) · [Valores calculados](evidencia_adelanto.txt).

La tabla inicial se actualizó ampliando el censo exacto a s=18 y contando la cola desde 19. El numerador coincide exactamente con el resultado de Weaver a reloj 28. [Auditoría del antecedente y las cifras](AUDITORIA_EXTERNAS.md).

**Consecuencia conjunta.** Para cualquier tope finito b se conserva más del 78 % de las clases de la familia 9X+1 al aplicar sólo estas predecesoras (para b pequeño la supervivencia puede ser aún mayor). Al plazo t≥122, en cada una de esas clases el [encuentro triangular](ADELANTO_TRIANGULAR.md) añade por lo menos Dₜ₋₁₂₂ clases binarias de las Dₜ que aún no han descendido en la parte multiplicativa. Por tanto, la densidad natural de la ganancia triangular respecto de todos los supervivientes al descenso es al menos (0,78/9)·2⁻¹²², uniforme en los topes finitos b y t≥122. Es una garantía inferior; la ganancia efectiva puede ser mayor.

Si se exige una [pendiente directa mayor que K](ANTEPASADOS_POR_FACTOR.md), la masa de las clases compatibles es a lo sumo 1/K² para todo K≥1.
