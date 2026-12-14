# Qué permite la primera cita después de las divisiones

[Pregunta de Mersenne](PRUEBA_MERSENNE.md) · [Sincronía](RELOJES_MERSENNE.md) · [Lean](CompararAlturas.lean) · [Control](control_vertice.py) · [Datos](evidencia_vertice.txt)

## Una caracterización para todo K

T divide por dos a los pares y aplica (3x+1)/2 a los impares. Escribimos Z_B=3^B−1, el final de la subida inicial de 2^B−1. Los exponentes B y C son positivos. El plazo L permite dos relojes independientes i,j de T entre 0 y L, contados desde Z_B y Z_C. Se denota la existencia de tal encuentro por `Corto B C L`.

**Sea Z_B=2^K z con z impar, K≥1 y B>3K.** Para bajar a C=B−d≥1 con d≥2, [la barrera](BarreraMersenne.lean) excluye cualquier encuentro con plazo K. La [caracterización](CompararAlturas.lean) decide exactamente qué bajadas funcionan con plazo K+1.

1. Basta considerar 2≤d<K. Calcular a como el único residuo 0≤a<2^K tal que 3^d(a+1)≡1 módulo 2^K.
2. Escribir r=(3^d(a+1)−1)/2^K. Calcular T^K(a) y el número s de salidas impares entre esos K pasos.
3. **Hay encuentro si y sólo si T^K(a)=3r+1 y s=d+1.**

La decisión depende de K y d. Vale para todos los B de esa altura que cumplan el umbral. Un mismo d sólo puede pasar la prueba en **una** altura K. Sí pueden pasar varios d en la misma altura, como 24 y 26 para K=65.

El [control independiente](control_vertice.py) encuentra 17 parejas con d par y 3≤K≤119. Ahora la [tabla previa](PRUEBA_MERSENNE.md#quince-clases-con-encuentro-en-el-paso-k1) es exhaustiva para ese intervalo y ese plazo bajo B>3K. Se incluyen sólo d pares en ese recuento porque interesan las bajadas de par a par. El teorema también admite d impares. La comparación directa con 65 244 pares de exponentes hasta B=512 incluye ambos tipos de d.

## Por qué la prueba es necesaria

Para i≤L y x≥0 se tiene

    x+1 ≤ 2^L(Tⁱ(x)+1) ≤ 3^L(x+1).

Se obtiene multiplicando las cotas de un paso, que también valen si se deja el sitio sin avanzar. Por tanto una reunión de Z_B y Z_C exige 3^B≤3^(L+C), o **B−C≤L**. Para 2L≤B, cualquier exponente C que pueda reunirse está por encima o en L. Así la [sincronía](RELOJES_MERSENNE.md#relojes-independientes) permite comparar directamente al paso L, sin haber fijado el otro exponente.

Con L=K+1, de B>3K se sigue C≥2K. En el paso K las ramas están separadas y el lado B está en z impar. Su única pareja distinta con la misma imagen bajo T es 3z+1. Por tanto T^K(Z_C)=3z+1.

Escribir Z_C=a+2^K t. La igualdad 3^d(Z_C+1)=2^K z+1 da el residuo del punto 1 y z=r+3^d t, con 0≤r<3^d. Además t≥3^K porque C≥2K y K≥1. Por el traslado de los primeros K pasos,

    T^K(a)+3^s t = 3r+1 + 3^(d+1) t.

La cota de un paso da T^K(a)<3^K≤t. De aquí se deduce s≥d+1, pues un déficit de una unidad en el coeficiente de t no puede compensarse con T^K(a). Como s≤K se sigue 3r+1<3^(d+1)≤3^K≤t. Ambas constantes están en el intervalo de restos. Se obtiene la igualdad de constantes y la de exponentes. El recíproco es [optimo](OptimoMersenne.lean) y reúne z y 3z+1 en el paso siguiente.

## Al volver a usar la bajada más arriba

Supongamos que K,d pasan la prueba. Para B≥K+d+1 y Z_B divisible por 2^K, incluso si la división no es exacta en altura, se tiene

    T^K(Z_(B−d)) = 3·(Z_B/2^K)+1.

En particular, si Z_B=2^(K+s) z con s≥0, al cabo de K+s pasos las posiciones son

    z    y    3^u z + β,    u=1+⌈s/2⌉,    β=1+(s módulo 2).

El segundo lado imita a 1 durante los s pasos añadidos. Es el contenido de [copia](CompararAlturas.lean). Si el mismo d pasara la prueba en K+s con s>0, al elegir B suficientemente grande con 2^(K+s) divisor de Z_B ambas fórmulas darían 3z+1=3^u z+β con z positivo y u≥2. Esto es imposible. Hay tales B, por ejemplo 2^(K+s)(K+s+d+1). [unica](CompararAlturas.lean).

**Demora adicional.** Para s≥1 y B≥3(K+s)+3 no hay encuentro de Z_B y Z_(B−d) con ambos relojes ≤K+s+u. Se permite que la altura sea mayor que K+s. En efecto, d+1≤K y la cota de B permite usar [simultaneo](CompararAlturas.lean) con el plazo indicado. Quedaría por reunir z y y=3^u z+β en u pasos, con z≥2. Se tienen las alternativas

- 2^u(T^u(z)+1)=3^u(z+1) si sólo hay impares, y a lo sumo (2/3)·3^u(z+1) si aparece un par.
- 2^u T^u(y)=y si sólo hay pares, y al menos 3y si aparece un impar.

Si hay un par por la izquierda, la primera cota es a lo sumo 3^u z. Si hay un impar por la derecha la segunda supera 3^u(z+1). Cualquiera de esos casos excluye la reunión. En el restante se necesitaría β=3^u−2^u>2. [separado y demora](CompararAlturas.lean).

## Cuánto cuesta bajar cuatro

Para la bajada d=4 la única altura óptima es 13. Con H≥14, ν₂(Z_B)=H y B≥3H+3, todo encuentro con Z_(B−4) exige

    max(i,j) > H + ⌈(H−13)/2⌉ + 1.

En la otra dirección, **para cada H≥5 existe una progresión infinita de exponentes de altura exacta H que consigue la bajada de cuatro en a lo sumo 23H+139 pasos**. Se demuestra en [toda_altura](ProgresionesMersenne.lean) mediante la [elección de bits del exponente](VERTICE_MERSENNE.md). Las cotas dan orden lineal para el menor plazo alcanzable eligiendo un exponente a esa altura. La cota superior no garantiza un encuentro para todo exponente de la clase.

Para H=14, por ejemplo, la exclusión llega hasta 16. El [constructor](evidencia_vertice.txt) da B=356352 módulo 2^19 con cita en 21 pasos. No se afirma que 21 sea el mínimo.
