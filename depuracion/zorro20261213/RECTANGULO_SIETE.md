# Ratón, Leonas y Vicuñas · Rectángulos y ocho valoraciones consecutivas

17 de diciembre de 2026 · C243, B234 y A233 · [Cruces](CRUCE_SIETE.md) · [Regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) · [Lean](RectanguloSiete.lean) · [Control](evidencia_rectangulo_siete.txt)

Usar T en positivos, la mitad del par y (3x+1)/2 en impares. Continuar tras 1. La relación ∼ permite cualquier encuentro con relojes independientes. En la fila 19 escribir p=t+1≥1, qₜ=24p−5, U(p)=9p−2, V(p)=81p−17. Así U(p)=uₜ y V(p)=yₜ. La pregunta P(t) es U(p)∼V(p).

**Se puede elegir cualquier entero fijo D≥0.** Dentro de los p múltiplos de 8192 basta exigir P(p−1) para las ocho valoraciones ν₃(p)=D,…,D+7. En los demás p pares se conservan también las valoraciones inferiores. Los p impares siguen las exclusiones de [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo). La reducción conserva cualquier cota de potencia con exponente positivo para la cantidad de separaciones de una clase fija.

## C243 · El rectángulo de cuatro preguntas

Para m≥1 entero tomar los cuatro valores de p

    A = 8192m             B = 12288m
    C = 8748m             E = 13122m.

En cada fila, el segundo valor es 3/2 del primero. En cada columna el inferior es 2187/2048 del superior. Estos cocientes dan encuentros exactos.

| Preguntas enlazadas | Primer extremo | Segundo extremo | Sitio |
|---|---|---|---|
| A y B | T²(U(A)) | T(U(B)) | 55296m−1 |
| C y E | T²(U(C)) | T(U(E)) | 59049m−1 |
| A y C | T¹¹(V(A)) | V(C) | 708588m−17 |
| B y E | T¹¹(V(B)) | V(E) | 1062882m−17 |

Para el enlace horizontal, si 4∣p se obtiene 9p/2−1 tras una mitad y 27p/4−1 tras el paso impar. Desde U(3p/2) basta una mitad. Para el enlace vertical, si 2048∣p la [vuelta de −17](../raton20261212/Salidas.lean) transforma 81p−17 en 81·2187p/2048−17. El mismo valor de m interviene en todo el cuadro.

Llamemos α,β a las clases de encuentro de los sitios primero y segundo de la tabla y γ,δ a las de los dos últimos. Así las preguntas en A,B,C,E son respectivamente α=γ, α=δ, β=γ, β=δ. **Tres afirmativas siempre implican la cuarta.** Para una clase fija x, marcar un índice cuando exactamente uno de sus extremos pertenece a x. La suma de las cuatro marcas es par porque cada vértice interviene dos veces. En particular cualquier marca tiene al menos otra en el mismo rectángulo. El argumento no exige que existan cuatro clases diferentes.

## B234 · Elegir ocho valoraciones sin circularidad

Sea R el conjunto de t de A231, que ya basta para Collatz. Todas sus exclusiones son t pares. Escribir b=ν₃(p) y conservar el conjunto R_D de los t∈R sujetos a estas condiciones.

| p=t+1 | Condición adicional |
|---|---|
| p impar | ninguna |
| p par, 8192∤p | b≤D+7 |
| 8192∣p | D≤b≤D+7 |

Se tiene **Collatz ⇔ P(t) para todo t∈R_D**. La necesidad se sigue por encuentro en 1. Para la suficiencia basta recuperar todas las preguntas omitidas dentro de R. Sólo se usan rectángulos de p pares, así que sus cuatro índices t siempre pertenecen a R.

- Si b≥D+8 y p par, entonces 13122=2·3⁸ divide p. Colocar p en E. Las valoraciones en A,B,C son b−8, b−7, b−1. Todas bajan y permanecen en D o más. Por inducción se resuelven las tres, luego E.
- Si b<D y 8192∣p, colocar p en A. Las valoraciones en B,C,E son b+1, b+7, b+8. Todas aumentan y quedan a lo sumo en D+7. Cada rama termina en cuanto entra en la franja o pierde la divisibilidad por 8192.

Las dos sustituciones nunca se necesitan una a otra. En particular D=0 permite eliminar todos los t≡−1 mod 13122 mediante tres consultas menores. Con D=1 también se puede omitir el primer K de [C241](CRUCE_SIETE.md#c241--tres-encuentros) si ν₂(9t+8)≥14. En ese caso K+1=2^(s−1)v con 3∤v. Elegir D=1 devuelve al conjunto conservado la valoración 8 que D=0 eliminaba.

## A233 · El coste de todas las sustituciones

Fijar una clase de encuentro x. Sea F(W) la cuenta de sus marcas en R_D con p≤W y G(W) la cuenta en R. El caso W<1 tiene valor cero. Poner λ=2/3 y μ=2048/2187. Para W≥1 vale

    G(W) ≤ ∑_{i,j≥0} F(λⁱ μʲ W)
           + ∑_{i,j≥0, 1≤i+7j≤D+7} F(λ^(−i) μ^(−j) W).

En efecto, desde una marca omitida seguir en cada sustitución alguna de las otras tres marcas posibles cuya existencia asegura C243. Desde E los tres factores para cambiar p son λ, μ y λμ. Desde A son sus recíprocos. En el segundo sentido i+7j es exactamente el aumento acumulado de b, menor o igual a D+7. Las marcas ya conservadas usan i=j=0 en la primera suma.

Para i,j y sentido dados, cada punto de llegada determina un único p inicial por división. Por eso se suman pares de exponentes una sola vez, aunque un mismo producto tenga muchos órdenes de ejecución. Las sumas sobrecuentan puntos si tienen varios testigos, lo cual sólo aumenta la cota.

Supóngase F(W)≤cW^β para β>0. La primera suma es a lo sumo

    c W^β / ((1−λ^β)(1−μ^β)).

En la segunda sólo hay un número finito de dilataciones para D fijo. Por tanto G(W)=O_D(W^β), admitiendo dependencia en la clase y β. El paso de R a toda la fila usa [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo) porque cada marca omitida allí tiene un destino propio con q menor que 32 veces el de partida. Como q=24p−5, las cotas de potencia en p y q son intercambiables. La demostración no da una constante uniforme para un D que crezca con W.

En particular, la [regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) para pendientes en R_D daría O(23ⁿ) pendientes por bloque. La suma de bloques hasta W da F(W)=O(W^β) para β=log₃₂23<0,91. Por transporte se contradice la cota de frontera de una clase excepcional. Sigue abierta la desigualdad de pendientes en R_D.

## Evidencia

[RectanguloSiete.lean](RectanguloSiete.lean) demuestra los cuatro encuentros, las cuatro implicaciones, la paridad de las marcas, las razones de escala y la equivalencia para todo D. Usa divisibilidad directa sin necesitar una función de valoración. La suma y su aplicación a la frontera son pruebas escritas. El [control](control_rectangulo_siete.py) comprueba las órbitas y recorre las sustituciones por enteros. [Resultados](evidencia_rectangulo_siete.txt) y [axiomas](evidencia_lean_rectangulo.txt).

    python3 -B control_rectangulo_siete.py --radio 10000 --tope 25 --cortes 0 1 2 8 15

La [clasificación de L](FASES_DERECHA.md) explica qué ocho K permanecen en la familia de rachas largas y dónde se sitúan los K que conservan los dos lados.
