# Ratón, Leonas, Cigarras y Vicuñas · Aislamiento en toda la franja

17 de diciembre de 2026 · C262, B253 y A252 · [Primera proyección](FRANJA_TARDIA.md) · [Red de lados](INDUCCION_IMPARES.md)

## C262 · Un quinto de la altura sin vecino

Se usa T en positivos, a/2 para el par y (3a+1)/2 para el impar, incluso tras 1. La red tiene los lados xₖ=9k+2 e yₖ=81k+20, 0≤k<N. Cada lado lee todos los terminales de las bajadas gratuitas P,D,R,V desde las fechas enteras de 0 a E. Una arista exige una etiqueta común, también si un lado no es elegido.

**Para cada h≥100000, con N=2^(h+1) y E=⌊h/5⌋, hay al menos 2^(3h/100) índices derechos elegidos en 2^h≤p<N aislados hasta E inclusive.** En particular no hay descenso desde esos lados, sin límite sobre el número de enlaces. Se cuentan índices distintos y sólo se asegura una cota inferior. Este resultado no controla el código propio a seis quintos de la altura.

El criterio local admite p<N≤2p y E≥0. Definir

    Q=⌊(17E+30)/7⌋+1,      x=81p+20,      F(x)=3^r u para x+1=2^r u, u impar.

Basta que 3^Q divida p, r≥E+2 y F(x)≡3 módulo 4. La [primera proyección](FRANJA_TARDIA.md#b252--una-obstrucción-para-todos-los-visitantes) pedía además estar en una zona pequeña junto al techo. Aquí la órbita de 20 permite usar la franja entera.

## B253 · El obstáculo entre 10 y 11

La única etiqueta de x es s=54p+13 por el mismo comienzo de impares de B252. Supongamos que otro lado de origen A lee s mediante j≤E pasos de T y luego n bajadas. Cada bajada de b a c cumple 4(c−1)≤3(b−1). De T(z)+1≤3(z+1)/2 y de A+1≤81N≤162p resulta

    (4/3)^n (s−1) ≤ TʲA−1 < (3/2)^j 162p < (3/2)^(j+3)(s−1).

Como (4/3)^10>(3/2)^7 se deduce 7n<10(j+3), luego n+j<Q.

### La inversión y el primer entero

Invertir desde s las n bajadas y luego los j pasos. Evaluar al mismo tiempo la misma composición en 13. Las primeras inversas son 2z, 2z+1, (4z−1)/3 y (3z+1)/2. Las últimas son 2z y (2z−1)/3. En todo prefijo se tiene

    valor real = a + 54pλ,      λ=2^u 3^v,      u+v≥0,      a+1≤14λ,

con a la evaluación racional en 13. Las cuatro propiedades se obtienen por composición como en [B252](FRANJA_TARDIA.md#invertir-también-en-un-valor-que-no-es-terminal). Cuando u≥0 la diferencia es múltiplo entero de 81 porque v≥−(n+j) y 3^Q divide p. En particular a es entonces entero y conserva el resto real módulo 81.

Al acabar las n inversas libres, sean λ₀, u₀ y a₀ los valores respectivos y sea d=max(0,−u₀). Cada inversa libre g cumple g(z)−1≥pendiente(g)·(z−1). Por ello a₀≥1+12λ₀ y λ₀≥(3/2)^d. En cada una de las primeras min(d,j) inversas ordinarias, a+1 conserva al menos dos tercios de su valor anterior mientras éste sea positivo. Por inducción, después de i de estas inversas

    a+1 ≥ (2/3)^i (2+12λ₀) ≥ 12.

Así se mantiene la positividad. Si j≥d, justo después de d inversas ordinarias **a es un entero ≥11**. En efecto cada inversa ordinaria aumenta u en uno. Desde allí todos los a son enteros positivos. Si se invierte entre enteros positivos un paso de T, la rama queda determinada al leerlos en sentido directo, pues (2z−1)/3 cuando es entero es impar y 2z es par.

### El origen proyectado

En el extremo final A=a+54pλ. Se tiene λ<3 en el lado derecho y λ<1/3 en el izquierdo, por positividad y N≤2p.

* Si u<0, escribir λ=(3/2)^(−u)·3^(u+v). Sólo caben 3/2 y 9/4. En ambos casos u+v=0 y las únicas ramas son (3z+1)/2 y (2z−1)/3. Se cumple A+1=λ(s+1). Con 9/4 se tendría A≡8 módulo 9, imposible. Con 3/2 se recupera x, que no tiene representación izquierda en el corte porque 9p+2≥N.
* Si u≥0, se tiene j≥d. En el lado derecho a≡20 módulo 81 y a+1≤14λ<42, de modo que a=20. En el izquierdo a≡2 módulo 9 y a+1<14/3, de modo que a=2. Si j>d, al aplicar T exactamente j−d veces a ese 20 o 2 se debe recuperar el entero ≥11. Es imposible. Desde la primera fecha se permanece en {1,2,4,5,8,10}.
* Si j=d>0, se tiene u=0 y λ es una potencia entera de tres, necesariamente 1 por λ<3. Esto excluye a=20, y el lado izquierdo requiere λ<1/3. Si j=d=0, a₀≥13 excluye a=2. Dos o más inversas libres darían a₀≥1+12·16/9>20. Cero inversas dan 13 y una sola lleva a 20 únicamente con (3z+1)/2, que recupera el origen propio.

Se han agotado los lectores de s. El argumento no presupone que las ramas libres sean legales en 13.

### Contar la clase sin acortar la franja

Fijar r=E+2 exactamente y 3^r u≡3 módulo 4. Es una clase de p módulo 2^(E+4) porque 81 es impar. Para E≥1 da p≡3 módulo 8. Con p≡0 módulo 3^Q el período total es K=2^(E+4)3^Q. Por 3^200<2^317 y 7Q≤17E+37, para h≥100000 y E=⌊h/5⌋,

    log₂ K < E+4+317Q/200 ≤ h−3h/100−1.

Hay al menos ⌊2^h/K⌋≥2^(3h/100) soluciones. Es una garantía explícita obtenida con margen en los redondeos. No se determina la primera altura útil.

[AislamientoQuinto](AislamientoQuinto.lean) verifica la órbita pequeña, los restos y exclusiones numéricas, las potencias y el margen con h≥100000. La composición de las ramas, el paso a los enteros y el recuento por períodos se prueban por escrito. [Axiomas](evidencia_lean_aislamiento_quinto.txt).

## A252 · Inversión en los dos extremos

[Control](control_aislamiento_quinto.py) · [Evidencia](evidencia_aislamiento_quinto.txt)

Para E de 0 a 16 y h=5E+25 se cuentan todos los miembros de la progresión. Se toman el primero y el último y se invierten [todas las entradas posibles a s](contraste_franja_tardia.py) sin usar la proyección. Ninguno de los 34 lados tiene vecino hasta E. El borde E=0 usa p≡7 módulo 8. En h=105 hay 39284 índices de la clase. El control de entradas sólo se aplica a sus extremos.

En los siete plazos indicados por el parámetro de bordes se suma 2^(E+4) al mínimo de la clase. Así se conserva el comienzo binario y se rompe la condición ternaria. Aparece otro lector en tres casos. Para E=9 y E=13 tiene código inferior a fechas 3 y 2. Para E=11 tiene código superior a fecha 5. Esto muestra que quitar la condición puede perder el aislamiento. No se prueba que la potencia usada sea necesaria.

Las filas de recuento con E=⌊h/5⌋ dan la longitud binaria del número exacto de soluciones y la cantidad de extremos distintos. Para h=100000 y 200000 hay 3005 y 6021 cifras binarias respectivamente. Allí se comprueba la cota por potencias enteras y las condiciones locales, sin desplegar el árbol de entradas.

```sh
python3 -B control_aislamiento_quinto.py --maximo 16 --alturas 400 500 700 1000 10000 100000 100001 100004 100005 200000 --bordes 3 5 7 9 11 13 15
```

Compilar AislamientoQuinto con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
