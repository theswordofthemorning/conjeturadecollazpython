# Ratón y Leonas · Una sola prueba para saber si hay árbol finito

15 de diciembre de 2026 · [Estabilidad en las rachas](MESETA_UNIVERSAL.md) · [Primeras ternas](COPA_17.md) · [Tandas](TANDAS.md) · [Ejemplos](evidencia_arbol.txt)

**Si la copa ya da una terna C₂, una sola evaluación de la fórmula directa decide si hay una profundidad común para toda la progresión.** Cuando la respuesta es negativa, cada origen tiene sin embargo su primer encuentro certificado. La espera puede crecer sin cota al cambiar de origen.

## Decisión

Se usan [el mapa T y las condiciones de visita](MESETA_UNIVERSAL.md#qué-visita-se-admite). F pide un visitante menor afín al centro. C₂ pide dos, uno en cada objetivo lateral. Sea n>0 con C₂ en el corte H y sean

    M=9·2ᴴ,   nₜ=n+Mt,   w=peso_H(n),   B=H−w,   t≥0.

La terna se conserva para cada nₜ, pues los dos visitantes crecen con pendientes a lo sumo M y sus objetivos se desplazan en las potencias de tres que corresponden a cada lado. Llamamos profundidad común a la existencia de d≥0 con F en H+d para todos los nₜ. Equivale a cubrir la progresión mediante un árbol binario finito de visitas directas. Cada cifra abierta duplica el paso de la progresión. Un árbol finito se puede completar hasta la profundidad máxima por persistencia de F. Recíprocamente basta mirar los 2ᵈ representantes a esa profundidad.

1. Elegir K≥0 con 2^(K+1)·3ᴮ<3^(K+1). Sirve K=3B.
2. Resolver Tᴴ(n)+1+3^(w+2)r≡0 módulo 2ᴷ. El coeficiente impar da una solución única módulo 2ᴷ. Usar cualquier representante r≥0.
3. Poner N=n+Mr, J=H+K, Y=Tᴶ(N). **Hay profundidad común exactamente si F vale en el corte J para N+9·2ᴶ·8Y.**

También se puede trabajar en N sin levantar al índice 8Y. Para cada reloj j≤J+3, buscar b positivo con Tʲ(b)=Y, v=pesoⱼ(b)≤peso_J(N)+2. Escribir P=peso_J(N)+2 y D=2ʲ·3^(P−v). Se exige D≤9·2ᴶ y al menos una de las condiciones b<N o D<9·2ᴶ. Esta es la condición PotencialF. La búsqueda es finita, pues b≤2ʲY. Las inversas omiten el recorrido de ese intervalo.

## Cómo se recupera al visitante

En cualquier reloj j y desde cualquier m, con v=pesoⱼ(m), se tiene

    ⌊Tʲ(m)/3ᵛ⌋ = ⌊m/2ʲ⌋.

Comparar ambos cocientes con un umbral entero t. Por inducción, al añadir el último paso y usar el umbral 2t en el anterior, se obtiene la equivalencia. Para el paso impar se usa que 3x+1≥3A equivale a x≥A para enteros. Véase [OrigenVisita](OrigenVisita.lean).

Si Tʲ(m)=Y+3ᴾi, con v≤P, se sigue que m≥2ʲ·3^(P−v)i. Restar esa cantidad preserva las j paridades y da un origen b con llegada a Y. Para Y>0 también b>0. Luego todo visitante en el índice i es de la forma b+Di. Es menor que N+9·2ᴶi sólo si b<N o D<9·2ᴶ.

En el segundo caso, sea g=9·2ᴶ−D. Como g es múltiplo positivo de 2^min(j,J) y j≤J+3, se tiene 2ʲ≤8g. Además b≤2ʲY porque cada paso conserva al menos la mitad. Así b≤8Yg y a partir de i=8Y el visitante es estrictamente menor. En el primer caso basta D≤9·2ᴶ para que lo sea desde i=0. [TestigoProgresion](TestigoProgresion.lean) demuestra la equivalencia y la permanencia desde el índice elegido.

## Por qué basta un descendiente

**Necesidad.** Si cualquier miembro admite F en H+a con 2ᵃ divisor de su altura aumentada en H, por la [meseta](MESETA_UNIVERSAL.md) ya la admite después de min(a,K) pasos. Levantar el índice conservando esas cifras permite forzar K impares y escoger un índice al menos r. La fórmula se conserva y se prolonga hasta J. El nuevo miembro está en N+9·2ᴶi con i≥0 y aporta PotencialF. Una profundidad común d siempre proporciona tal miembro al forzar d impares. Este razonamiento vale aun sin C₂.

**Suficiencia.** Sea R=r+2ᴷ·8Y. Entre los índices t≥R, todos los que leen K impares admiten F en J porque son exactamente los de la forma r+2ᴷi con i≥8Y. Los demás tienen a=v₂(Tᴴ(nₜ)+1)<K. La terna da F a más tardar en H+a+2. Para los índices t<R se usa la misma terna y la cota 2ᵃ≤Tᴴ(n+MR)+1. Por tanto basta el plazo adicional

    max(K, ⌊log₂(Tᴴ(n+MR)+1)⌋) + 2.

[FamiliaTerna](FamiliaTerna.lean) prueba la transmisión y la cota. [ArbolFinito](ArbolFinito.lean) prueba ambas implicaciones, en particular `decideArbol` y `enTestigo`. Se formaliza la existencia de profundidad común. La equivalencia con árboles finitos se deduce por escrito.

## La fecha cuando falla la prueba

Si no hay profundidad común, ningún nₜ admite F en su racha hasta H+a inclusive, por la necesidad anterior. La pendiente satisface 9·2ᴴ≤3^(w+2), pues de otro modo el reloj cero sería potencial ya en H. En H+a la altura aumentada vale tres veces un impar. Al leer la entrada par, su imagen vale 1 módulo 3. Sólo admite predecesor par. Por eso un visitante de reloj positivo en H+a+1 ya habría llegado en H+a.

Sólo queda la posibilidad de tomar como visitante el propio destino en H+a+1, con reloj cero. Debe ser menor que nₜ y se necesita 3^(w+a+2)≤9·2^(H+a+1). Para a≥2 lo impide 3ᵃ>2^(a+1). En H+a+2 la terna siempre funciona. La primera fecha es por tanto **H+a+2**, salvo si a<2 y se cumplen ambos requisitos de reloj cero, en cuyo caso es **H+a+1**. Véanse [ParTerna](ParTerna.lean) y [FechaUniversal](FechaUniversal.lean).

## Dos familias completas

| n | H | Sitio del centro | Visitante izquierdo y reloj | Visitante derecho y reloj | Primer corte directo |
|---:|---:|---:|---:|---:|---|
| 26367 | 15 | 47516 | 15838 en 0 | 6591 en 13 | 16 si a=0, 17+a si a≥1 |
| 10917631 | 23 | 18674861 | 6224953 en 0 | 3886207 en 12 | 24 para todo t |

En la primera, K=13, r=2963, N=873850623 y Y=306468738674. A 28 pasos la única inversa admisible en N es la identidad, con pendiente igual al módulo. Falta PotencialF. Para a=0 el destino es (47516+531441t)/2, menor que 26367+294912t, y 531441≤589824. Para a=1 falla la pendiente porque 3¹³>9·2¹⁷. Para a≥2 se aplica la regla general.

En la segunda, en H sólo hay identidad. A 24 pasos basta dividir por paridad del índice. En t=0 el visitante 8188223 llega en 22 pasos a 28012292. En t=1 el propio destino 73907512 sirve con reloj cero. Los dos se prolongan por sus progresiones, cada una de paso 9·2²⁴.

[EjemplosArbol](EjemplosArbol.lean) certifica ambas ternas, la ausencia de profundidad común en la primera y las dos fechas de la segunda. La distinción entre a=0 y a=1 para la primera se calculó arriba por escrito. Los siete módulos pasaron Lean 4.32.2 con `#print axioms` y a lo sumo propext, Classical.choice y Quot.sound. [El control independiente](control_arbol.py) contrasta la decisión en N y en el índice 8Y, y verifica por trayectorias los dos lados y la fecha en los primeros 4096 miembros de cada familia.

```sh
python3 -B control_arbol.py --maximo 4095
```

El resultado separa dos tipos de cobertura de la copa. Cada una de estas familias tiene encuentros con menores. Sigue pendiente controlar las familias que aún no tienen encuentro y enlazar la cobertura completa con el 1.
