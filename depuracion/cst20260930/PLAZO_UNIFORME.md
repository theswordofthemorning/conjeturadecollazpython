# Ocelotas. Cuándo el primer cruce del esqueleto garantiza el descenso

Tome **cualquier** entero n≥2. Use el atajo T(n)=n/2 si n es par y T(n)=(3n+1)/2 si es impar. Cuente un paso por aplicación de T. Si el esqueleto 3ˢ/2ᵏ cae por primera vez por debajo de uno en los primeros **13 132 pasos**, entonces en ese mismo paso el valor de la trayectoria cae estrictamente por debajo de n. Aquí s cuenta las entradas impares desde el índice 0 hasta k−1. Lean comprueba este resultado para semillas de cualquier tamaño, usando la tabla local hasta 4 912 740 y sin hipótesis de censo externo. La existencia de ese primer cruce para cada semilla sigue abierta.

## Del suelo a un plazo uniforme

Sea N un entero positivo y suponga certificada la igualdad de descenso en el primer cruce para las semillas de 2 a N. Para cualquier semilla mayor, si el primer cruce k fallara, todos los valores hasta ese instante serían como mínimo n. Antes de k esto se sigue de Pⱼ≥1 y xⱼ≥nPⱼ. En cada salida impar desde x≥N se cumple 2T(x)=3x+1≤(3+1/N)x. En las pares se cumple 2T(x)=x. Multiplicando y usando xₖ≥n,

    s ln 3 < k ln 2 ≤ s ln(3+1/N) ≤ s(ln 3 + 1/(3N)).

Escoja a/b y c/d de determinante bc−ad=1 que cumplan

    a(ln 3+1/(3N)) < b ln 2,       d ln 2 < c ln 3.

Entonces bs−ak y ck−ds son enteros positivos. La identidad d(bs−ak)+b(ck−ds)=k implica k≥b+d. La fracción intermedia (a+c)/(b+d) satisface el intervalo logarítmico en las tres filas. Por tanto esta desigualdad, por sí sola, permite ese par de enteros. Realizarlo como trayectoria sería un requisito adicional.

| Cobertura de semillas | a/b | c/d | Primer cruce garantizado si k≤ |
|---|---|---|---:|
| Núcleo Lean hasta 4 912 740 | 7621/12079 | 665/1054 | **13 132** |
| Censo propio hasta 700 000 000 000 | 79335/125743 | 111202/176251 | **301 993** |
| Corolario 5.4 de Rozier–Terracol hasta 2,8·10¹⁹ | 397573379/630138897 | 6189245291/9809721694 | **10 439 860 590** |

El [módulo Lean](OcelotasPlazoUniforme.lean) prueba el producto, las dos desigualdades logarítmicas, el lema de Farey y las tres aplicaciones. En la primera fila importa la [tabla de residuos](OcelotasResiduosFinito.lean). Para verificarla en esta sesión se distribuyeron las mismas 91 hojas del núcleo en doce módulos temporales y se compusieron los mismos 91 teoremas de ensamblaje. Las otras dos filas conservan un argumento explícito de tipo `Cubierto N`. El [censo local](censo_46/cobertura.json) y la cobertura de los autores son sus respectivas premisas. El [cotejo independiente](cotejar_plazo_uniforme.py) usa cotas racionales de los logaritmos y verifica también el primer par admitido. [Salida de Lean y del cotejo](evidencia_plazo_uniforme.txt).

## Antecedentes y utilidad en el mapa

Rozier y Terracol ya incluyen el plazo 301 993 en su teorema 5.3 sobre tramos paradójicos, incluso fuera de un primer cruce. Su corolario 5.4 trata las semillas hasta 2,8·10¹⁹. El plazo 10 439 860 590 para el primer cruce ya figura en el trabajo de De Jesús y su reseña en MathWorld. La aportación de esta ficha es el certificado local que se aplica directamente a cualquier semilla y la deducción común de los tres plazos. [Rozier y Terracol, teorema 5.3 y corolario 5.4](https://arxiv.org/pdf/2502.00948) · [De Jesús, versión 4](https://hexagonmath.org/2611.00459v4) · [MathWorld](https://mathworld.wolfram.com/CollatzStoppingTime.html).

En una fuga hipotética, un mínimo físico que falla como mínimo del esqueleto tendría un primer cruce sin descenso. Cualquiera de los plazos anteriores acota por abajo la espera de esa excepción, con las premisas de su fila. [Perdices y las alturas de última salida](../exploracionriemann20261122/UMBRALES_PUROS.md).
