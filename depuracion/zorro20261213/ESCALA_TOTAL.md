# Ratón, Leonas, Cigarras y Vicuñas · Una escala por destino

16 de diciembre de 2026 · C93, B84 y A83 · [Fichas de regreso](REGRESO_TOTAL.md) · [Plazos](PLAZO_TOTAL.md) · [Control independiente](CONTROL_FIBRA_TOTAL.md)

Trabajamos con enteros positivos y T par igual a la mitad, T impar igual a (3x+1)/2, también después de 1. Para xₗ=9l+2 con l≥0, sea t el primer tiempo positivo de regreso a la clase 2 módulo 9 y xⱼ el valor alcanzado. S(x) reúne los terminales accesibles por las [bajadas P, D, R y V](RED_HUELLAS.md), incluida la ruta vacía. S(H,x) es la unión de S(Tⁱx) para 0≤i≤H. La fibra de j comprende todos los orígenes con primer destino xⱼ.

## Una sola fecha antes del regreso

Usamos la ficha xₗ=4ᵖa, a≡2 módulo 3, a+1=2ʳu con u impar y 36j+9=3^(r+b)u, donde p∈{0,1,2}, b∈{0,1} y t=2p+r+2. Escribimos Z=xⱼ, A=8j+1 y B=2A+1.

1. Las primeras 2p divisiones no cambian el conjunto de hojas entre sus extremos. Si p es positivo, a es 5 u 8 módulo 9. [QuitarCuatro](QuitarCuatro.lean) reduce las ramas de 4a a las de a y trata también el factor 16. La equivalencia de rutas vale para metas terminales o impares congruentes con 2 módulo 3.
2. A lo largo de los r pasos impares, cada valor nuevo admite R de vuelta al anterior. La última fecha recorrida contiene todas las hojas anteriores. Tras i≤r pasos desde a queda la ficha con exponente r−i y parte impar 3ⁱu.
3. El valor al cabo de la racha es 36j+8 si b=0 y 12j+2 si b=1. La siguiente división par no añade hojas. Por tanto, para H<t y i=min(r,max(0,H−2p)) se tiene **S(H,xₗ)=S(Tⁱa)**. Véase [AntesTotal](AntesTotal.lean).

## El reinicio exacto

Las bajadas dan S(B)=S(A) y S(12j+2)=S(A). En el segundo caso R llega a A y P lleva a 6j+1, accesible desde A por D o por igualdad si j=0. Además S(24j+5)=S(36j+8)=S(A)∪S(Z). Las dos fechas finales desde cualquiera de los dos valores del punto 3 reúnen esa unión. Esto da, para H≥t,

**S(H,xₗ)=S(A)∪S(H−t,Z).**

Así dos antecedentes con igual margen tras la llegada tienen exactamente las mismas etiquetas. Si el más rápido ya regresó, cubre al más lento a plazo común. Pruebas en [DosPasosRegreso](DosPasosRegreso.lean) y [ReinicioTotal](ReinicioTotal.lean).

## Comparar plazos cualesquiera

Para cada j se usa la siguiente escala creciente por inclusión.

| Nivel k | Conjunto |
|---|---|
| 0 | Si j=3n+2, S(16n+11), una sola hoja. En otro caso, vacío |
| 1 | S(A) |
| k≥2 | S(A)∪S(k−2,Z) |

La primera inclusión procede de R desde A cuando j=3n+2. Las siguientes se obtienen ampliando el plazo. Pueden repetirse conjuntos.

- Si H≥t, tomar k=2+H−t.
- Si H<t, calcular d=r−i con i como en la primera sección. Para d+b>2, tomar k=0. La entrada al [reloj de la fuente](RELOJ_FUENTE.md) aún tiene pasos pendientes y sólo deja la marca inicial.
- Si d+b≤2, tomar k=2 cuando b=0 y d≤1. En los otros casos tomar k=1. Se comprueba sustituyendo los últimos valores de la racha por los de la sección anterior.

[EscalaTotal](EscalaTotal.lean) prueba que este cálculo devuelve exactamente S(H,xₗ). En particular, **dos prefijos de una fibra siempre son comparables por inclusión**, aunque sus plazos difieran. Esta propiedad permite elegir [un representante por destino](RED_INTERIOR.md). No ordena fibras distintas ni prueba descenso de índices.

[Axiomas y controles](evidencia_fibra_total.txt)
