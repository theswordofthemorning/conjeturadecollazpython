# Elegir el exponente menor

[Cuenta de prolongaciones](EXTENSIONES.md) · [Mersenne y −88](PRUEBA_MERSENNE.md) · [Control](control_extensiones.py) · [Resultados del control](evidencia_extensiones.txt)

## Qué conservar de cada órbita

Para T(x)=x/2 en pares y (3x+1)/2 en impares, el reloj m cuenta pasos sin detenerse en 1. El peso sₘ cuenta entradas impares en los pasos 0 a m−1. Escriba M(A)=2^A−1 y U(b)=(9^b−1)/8. Para cada b≥1, los exponentes 2b−1 y 2b llegan a U(b) tras su respectiva subida y tres pasos más. En particular U(1)=1.

A fecha m guardamos para cada i≥1 la marca

    (T^m(U(i)), 2i+sₘ(U(i))).

Si la marca de b es igual a la de algún 1≤i<b, hay descenso de exponente. Esa igualdad persiste al avanzar el reloj y también al sumar a ambos índices cualquier múltiplo positivo de 2^m. En efecto al sumar 2^m t, la semilla de índice i cambia en 2^m·9^i Q, con Q=(9^(2^m t)−1)/2^(m+3) entero. El incremento al final es 3^(2i+sₘ(U(i)))Q, idéntico en ambos miembros.

En cada b≥2 compare **a fecha b** con todos los índices anteriores positivos. Llame nueva a la marca si ninguno coincide. Para h=128r, j de 0 a 2^h−1, escriba L(i,j)=i+2^(2h)+2^h j.

**Todos los Mersenne positivos llegan a 1 si y sólo si para cada b con marca nueva existe un i entre 1 y b−1 tal que, para r arbitrariamente grande, las marcas de L(i,j) y L(b,j) coinciden a fecha 2h en más de 2^(127r) valores de j.**

[DescensoExtensiones](DescensoExtensiones.lean) prueba esta versión. En el sentido necesario sirve incluso i=1 por la llegada de ambos. En el suficiente se hace inducción fuerte en b. Una marca repetida usa directamente la llegada del anterior. Una nueva usa el [umbral](EXTENSIONES.md#una-cota-exponencial-para-cada-prefijo) para el par U(i), U(b) con ajuste 2(b−i), y la separación si llegara sólo U(i). Para r positivo la igualdad de marcas del test equivale también a una reunión de 2U(L(i,j)) y 2U(L(b,j)) con dos relojes libres hasta 2h+1.

En el [control entero](evidencia_extensiones.txt) se compararon los índices b de 1 a 1024, cada uno en su fecha b. Se incluye la base 1. Hubo **704 repeticiones y 320 marcas nuevas**. Con el único anterior i=b−7, cuando existe, hubo 150 repeticiones a esas mismas fechas. La primera repetición admitiendo todos los anteriores fue en b=16 con i=15. Son conteos finitos. La [cuenta por capas](NUEVAS_MARCAS.md) demuestra que siempre quedan infinitas marcas nuevas, incluso con dos relojes físicos de plazo ⌊6b/5⌋ desde U.

## Un descenso para toda una clase

Volvemos al índice n=b−7 y A=2n+13. Para todo v≥0 tome

    n=12+2^143 v,      A=37+2^144 v.

Entonces **M(A) y M(A−2) se reúnen a fechas A+146 y A−2+146**. En efecto la marca de 18 y la de 19 coinciden en el paso 143. La traslación anterior cubre toda la clase. [ClaseDoce.descenso y dos_menos](ClaseDoce.lean) certifican la identidad. Para v positivo el reloj b ya supera 143 y la marca queda retirada por [quitar_doce](DescensoExtensiones.lean).

Se puede comprobar cuánto antes aparece este descenso que el encuentro con el múltiplo por 729. La cuenta siguiente da una demora sin cota para este último, incluso midiendo desde el final de la subida. En ambos problemas los enteros son positivos. La reunión con un Mersenne menor permite usar inducción y por sí sola no asegura que el sitio común llegue a 1.

## El plazo exacto del salto de catorce

Sea s≥300, t impar positivo, n=12+2^s t y A=2n+13. En M(A) y 729M(A) se minimiza el máximo de los dos relojes desde las semillas. Usamos

    Q(s,t)=(9^(2^s t)−1)/2^(s+3),
    z=3^(188+⌊(s−300)/2⌋) Q(s,t).

| s | K | Residuo de z módulo 2^K que alcanza A+3+s+K |
|---|---:|---:|
| par | 10 | 941 |
| impar | 15 | 5731 |

**Nunca hay encuentro anterior y el plazo de la tabla se alcanza exactamente con el residuo indicado.** [ExponenteDoce.exacto](ExponenteDoce.lean) trata también los relojes independientes. Hay una única clase de t módulo 2^K que lo alcanza en cada s. Lean prueba la existencia de un representante 0<t<2^K y el éxito de toda la clase. La unicidad se deduce también directamente de Q(s,t)≡t Q(s,1) módulo 2^K al expandir (1+2^(s+3)Q(s,1))^t. El coeficiente es impar por la valoración exacta de 9^(2^s)−1.

Para el representante menor que 2^K, ⌊log₂ n⌋=s+⌊log₂ t⌋<s+K. Por tanto queda en FaltaM y cumple Pendiente por n≡0 módulo 4. En particular **t=1 sirve para s=364+512r, r≥0**. Estos centros necesitan diez pasos más que el plazo antiguo. Para s=300 y 301 los representantes son 641 y 24015 y el exceso es uno. Véanse [ClaseDoce.representante, pendiente y uno](ClaseDoce.lean).

### Cómo comprobarlo sin formar los enteros gigantes

En A+3 pasos el múltiplo y el Mersenne terminan en U(n) y U(n+7). La [sincronía previa](SincroniaNucleo.lean) obliga a que sean iguales los relojes de cualquier encuentro hasta A+3+s+15, ya que n≥4s+200. Avanzando hasta la fecha límite y usando [el tamaño de la rama](PlazoRama.lean) se exige también la igualdad de las marcas.

El único cálculo de trayectorias pequeñas para empezar es

    T^300(U(12))=2,    s₃₀₀=164,
    T^300(U(19))=1,    s₃₀₀=153.

Cada dos pasos se repiten los sitios y se suma uno a los dos pesos. Al trasladar por 2^s t en el índice, después de s pasos desde U, se obtiene

| s | Primer sitio | Segundo sitio | Peso ajustado del segundo menos el primero |
|---|---:|---:|---:|
| par | 2+z | 1+3^3 z | 3 |
| impar | 1+z | 2+3^4 z | 4 |

La [poda exacta](PodaMersenne.lean) da listas vacías entre los residuos impares al paso K−1 y listas de un solo elemento al paso K. El [control independiente](control_extensiones.py) recorre directamente todos los impares de los cuatro módulos. La deducción usa el ciclo de las dos semillas pequeñas y no requiere calcular la llegada de los miembros altos de la familia.

## Reproducción y pendiente

El tramo de extensiones de [comprobar_ocho.sh](comprobar_ocho.sh) compila los ocho módulos con sus dependencias y compara la salida del control. Las fórmulas de los plazos, el descenso de dos, los umbrales y las equivalencias se comprobaron con Lean 4.32.2 sin sorryAx. La estimación del número de prefijos en [la nota de extensiones](EXTENSIONES.md#cuántos-prefijos-no-superan-el-umbral) es escrita. Queda producir suficientes coincidencias para cada marca nueva. Una cuenta global puede dejar fuera una sucesión entera de prefijos de un mismo índice.
