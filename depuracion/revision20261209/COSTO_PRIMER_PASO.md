# Vicuñas. El menor presupuesto que consigue un encuentro en el primer paso

Sea T el atajo positivo. Fijamos v≥1. Entre **todos** los impares m divisibles por 3ᵛ pero no por 3^(v+1), y todos los visitantes 1≤a<m que alcanzan T(m), sea B(v) el mínimo número de salidas impares del visitante hasta ese encuentro. Un paso par también consume tiempo, pero cuesta cero impares. B(v) es el precio más bajo que se alcanza en la familia. Para un m concreto puede no haber visitante.

Sea Lᵥ el menor tiempo que tarda algún entero positivo Z≢2 mod 3 en llegar a 1 usando exactamente v+1 impares, admitiendo vueltas por 1→2→1. Entonces

    B(v) = v+1+d,       d = min {h≥1 : 2^(Lᵥ+h) < 3^(v+h)}.

| v | Lᵥ | d | B(v) | Un Z óptimo |
|---:|---:|---:|---:|---:|
| 1 | 4 | 5 | 7 | 1 |
| 2 | 6 | 5 | 8 | 1 |
| 3 | 8 | 6 | 10 | 1 |
| 10 | 22 | 11 | 22 | 1 |
| 20 | 42 | 18 | 39 | 1 |
| 40 | 70 | 12 | 53 | 27 |
| 60 | 107 | 21 | 82 | 1071 |
| 80 | 141 | 25 | 106 | 2919 |
| 100 | 174 | 27 | 128 | 13255 |
| 120 | 208 | 31 | 152 | 35655 |

**Ejemplo.** m=273 y a=191 llegan a 410. El camino desde 191 es 191 → 287 → 431 → 647 → 971 → 1457 → 2186 → 1093 → 1640 → 820 → 410. Los siete pasos que parten de un impar alcanzan el mínimo para v=1.

## Necesidad

Escriba m=3ᵛu, con u impar y 3∤u. T(m)>m. Un visitante que llega a T(m) debe acabar con un paso par desde 3m+1. La otra entrada sería m mismo, cuyas únicas preimágenes son sus duplicaciones sucesivas. El [lema de presupuesto](VicunasMenores.lean) con un paso del candidato obliga al visitante a utilizar al menos v+2 impares. Corte su trayectoria inmediatamente después del d-ésimo impar, dejando v+1 impares para llegar a 3m+1. Sea A el valor en el corte y L la longitud restante hasta 3m+1. Como A es una salida de paso impar, A≡2 mod 3.

El lema de techo Tᴸ(x)<3ˢu si x<2ᴸu y se usan s impares obliga a A≥2ᴸu. Los números A y Z=A−2ᴸu tienen la misma palabra de L bits y sus imágenes difieren en 3^(v+1)u. Así Tᴸ(Z)=1, Z>0 y Z≢2 mod 3. En particular, L≥Lᵥ. Cada paso impar multiplica x+1 por 3/2 y un paso par no lo aumenta. Por ello 2ᵈ(A+1)≤3ᵈ(a+1)≤3ᵈm. Sustituir A=Z+2ᴸu da la desigualdad estricta de la fórmula.

## Construcción que alcanza el mínimo

Con Z y L=Lᵥ óptimos elija cualquier u positivo impar congruente con −(Z+1)2⁻ᴸ módulo 3ᵈ. Es una unidad. Ponga

    A=Z+2ᴸu,      a=2ᵈ(A+1)/3ᵈ−1,      m=3ᵛu.

Hay d impares consecutivos de a a A, porque a+1=2ᵈk para k=(A+1)/3ᵈ. Siguen los mismos L pasos que desde Z, y finalmente el paso par hasta T(m). La identidad afín da Z≤2ᴸ/3^(v+1)<(3/2)ᵈ/3 y, como d≥1, (2/3)ᵈ(Z+1)<1. Esto y la desigualdad estricta del coeficiente de u dan 0<a<m, con infinitos representantes.

## Coste al crecer v

B(v)−v tiende a infinito. Si d quedara acotado en una subsucesión, la desigualdad para Z anterior lo restringiría a un conjunto finito. Para cada Z que llega a 1, sean τ su primera llegada y s sus impares hasta allí. Entonces L=τ+2(v+1−s)=2v+O(1), incompatible con 2ᴸ<3ᵛ(3/2)ᵈ. En el otro sentido, tomar Z=1 da limsup B(v)/v ≤ 1+ln(4/3)/ln(3/2).

**Corolario condicional.** Si se admite el teorema de peor raíz de Lean Assurance Lab, se tiene Mᵣ/r→1/Θ∞ para el menor largo inverso de r saltos impares, maximizado sobre las unidades ternarias. En la raíz 1 todos los padres legales siguen siendo enteros positivos. Si el último es 2 mod 3, una duplicación lo hace admisible. Por ello Lᵥ≤M_(v+1)+1. La fórmula anterior y el certificado externo Θ∞≥0,567427 dan limsup B(v)/v ≤ (1/Θ∞−1)/log₂(3/2) < 1,303231. El redondeo se verificó en Lean bajo la hipótesis numérica explícita. [Auditoría de las dependencias y el coste](AUDITORIA_EXTERNAS.md). La fuente considera también un umbral distinto, 2a+1<m. Nuestro verificador compilado reprodujo la ventana 16 de Leen, θ=0,561240. Usando esta ventana en los mismos pasos analíticos se obtiene la alternativa condicional limsup B(v)/v <1,336443, con redondeo comprobado en el núcleo local. La cifra 0,567427 de la ventana 20 de Wren sigue siendo un insumo externo. [Lean Assurance Lab, §2](https://rstation.ai/problems/collatz/papers/229/v1) · [Weaver](https://rstation.ai/problems/collatz/papers/127/v1) · [Wren](https://rstation.ai/problems/collatz/papers/109/v1).

Para computar Lᵥ se empieza con L=2(v+1) desde Z=1. Basta ensayar Z·3^(v+1)≤2ᴸ y detener cada trayectoria al agotar los impares. Cada mejora de L reduce el rango restante. Se cotejaron las 120 primeras valoraciones construyendo tres visitantes por fila, y hasta v=11 también por un árbol inverso independiente. Lean 4.32.2 comprueba el corte, el traslado, la desigualdad estricta y la racha construida. La equivalencia completa y las conclusiones asintóticas tienen prueba escrita. [Código](costo_primer_paso.py) · [Lemas Lean](VicunasCorte.lean) · [Resultados](evidencia_visitas_sin_tope.txt).
