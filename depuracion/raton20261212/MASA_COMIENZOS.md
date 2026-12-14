# Cuánta protección queda sin fijar el índice en cero módulo una potencia de tres

[Comienzos](INICIO_TERNARIO.md) · [Construcción por fila](FAMILIAS_EXPLICITAS.md) · [Cálculo exacto](masa_comienzos.py) · [Cotas redondeadas](evidencia_masa_comienzos.txt)

**Resultado.** Sea T par n/2 e impar (3n+1)/2 en los positivos. En una fila fija m=F(k)=r+96k, 1≤r≤96, exigir u salidas impares desde el quinto sitio P=T⁵(m). Se toma u≥13 fijo. Se permiten más condiciones binarias fijas compatibles en k. En la densidad natural relativa a esa progresión, se cumple lo siguiente.

| Fila | Cota inferior de la fracción sin visita de un menor de la fila hasta 5+u inclusive |
|---|---:|
| Cada una de las 96 | 11,95 % |
| Cada una de las diez de la [base X](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base) | 81,51 % |
| Fila 27 | 97,60 % |

El visitante dispone de **tiempo ilimitado**. Para u<13 se obtiene lo mismo si se fija además una continuación binaria que conserve Tᵛ(P)≥P hasta v=u+5. Las cifras son garantías inferiores conservadoras. El condicionamiento importa. Nada en ellas afirma que una fracción positiva de todos los enteros nunca reciba a un menor.

Hay también una lectura enteramente finita. Con presupuesto C≥5 para el menor y u≥C−5, bajo las condiciones anteriores al menos las mismas proporciones de los 3ᶜ restos de k están protegidas para todo m≥3ᶜ de la clase. Aquí «protegida» significa que no hay encuentro en los primeros 5+u pasos del mayor, contando también el sitio inicial. La condición k≡0 mod 3ᶜ era una forma de elegir un solo resto de esa población.

## Aplicación directa a la fila 27

En la [cuenta de una octava](FAMILIAS_EXPLICITAS.md#5-cuántos-se-pueden-garantizar-en-una-octava) se puede sustituir el único resto cero por todos los protegidos para C=J+1. Cada resto deja intacto el número de soluciones garantizadas por palabra porque el módulo no cambia. Los bloques y la cola binaria funcionan con cualquier resto de k. Para la clasificación basta m≥3ᶜ, condición cubierta por K≥I+L+R+1 en aquella cuenta.

En la fila 27 con J=64 esto multiplica la cota por al menos ⌈0,976·3⁶⁵⌉. Entre los números de 2049 cifras binarias quedan los siguientes mínimos garantizados.

- Más de 2^979 miembros de la fila tienen H_65=726 y H_64>2048.
- Más de 2^132 miembros de la fila tienen H_65=726 y H_64>2579.

Las dos cuentas usan cantidades de impares distintas. La [salida entera](evidencia_inicio_ternario.txt) muestra los parámetros. Este resultado aporta reuniones con un menor para una parte de la lista. La conexión de la lista completa sigue pendiente.

## 1. Separar la parte de la inversión que imita a −1

Usamos p=T⁵(r), g=1+S₅(r), q=3ᵍ y P=p+qk. Escribimos P′=p+ql, l<k, para el quinto sitio de otro miembro. Por el [cambio de relojes](INICIO_TERNARIO.md#contar-desde-los-números-de-origen), todo encuentro de la ventana da una visita desde P′ a un

    Yᵥ=(3/2)ᵛ(P+1)−1,      0≤v≤u,

en un tiempo d>v. Para plazos fijos y k grande hace falta ganancia directa estrictamente superior a (3/2)ᵛ, por la comparación de pendientes. Una igualdad requeriría d=v. Por [la desigualdad del inicio](INICIO_TERNARIO.md#la-desigualdad) con A=0, hay más de v salidas impares en el visitante.

Escoger el primer v visitado. Si v>0 la entrada final es par, pues una entrada impar pasaría por Yᵥ₋₁. Se retrocede desde Yᵥ hasta invertir exactamente v salidas impares, deteniéndose en la última de ellas. Agrupar las inversiones en pasos x↦(2^(f+1)x−1)/3, para f≥0, con el primer f positivo. La suma de f es E. La misma palabra es legal en −1 ya que Yᵥ≡−1 mod 3ᵛ. Si en la referencia se llega a −z, en la inversión real se llega a

    W=2ᴱ(P+1)−z.

Se genera z partiendo de 1 y aplicando z↦(2^(f+1)z+1)/3 cuando es entero. Para v=0 se usa únicamente E=0, z=1. Para v>0 se tiene 1<z<2ᴱ. La primera desviación produce un impar ≥3. Las siguientes conservan esta propiedad y el techo por inducción. En sentido contrario, a partir de z se divide 3z−1 por toda su potencia de dos. Se vuelve por primera vez a 1 en v etapas. Así cada z aparece a lo sumo una vez entre todos los pares E,v. Para cada E≥1 hay a lo sumo 2^(E−1) referencias. Es la [descomposición por desviaciones](../revision20261209/RAMPAS_SIN_TOPE.md#desviaciones-que-alcanzan-un-sitio-posterior) aplicada a la fila del quinto sitio.

## 2. Qué hay que sumar

Queda una palabra directa desde P′ hasta W de largo b y peso e que debe cumplir

    3ᵉ > 2^(b+E).                                            (1)

En efecto, las v impares y E pares ya apartadas aportan un factor (3/2)ᵛ/2ᴱ. Para una palabra fija, los orígenes P′=p+ql que la siguen forman una clase de l módulo 2ᵇ. Las llegadas tienen paso q·3ᵉ. Hay que exigir que su resto módulo q sea

    W₀ = 2ᴱ(p+1)−z mod q.

Si el resto coincide, exigir el valor de W módulo q·3ᵉ fija exactamente una clase de k módulo 3ᵉ. Su peso en la cuenta es 3^(−e). Esto incluye el coste de pedir que el visitante sea de la fila. Se suman los pesos con multiplicidad para obtener una cota superior, corrigiendo algunos solapamientos en la sección 4.

El [programa](masa_comienzos.py) separa dos casos.

1. Si e<g, la condición (1) implica 2ᵇ<3^(g−1). Se enumeran los 2ᵇ primeros índices l y se comparan sus imágenes módulo q.
2. Si e≥g, la palabra termina en un tramo de largo a que comienza en la primera de las últimas g salidas impares. Ese tramo fija por sí solo el destino módulo q, pues su numerador tiene coeficiente 3ᵍ en la entrada. Para cada a se cuentan por resto final las palabras con g impares que empiezan por impar. La suma de la tabla debe ser binom(a−1,g−1). Se puede comenzar con la entrada formal cero módulo q y aplicar las ramas de T usando el inverso de dos. A cada palabra compatible le corresponde un factor 3^(−g) multiplicado por

       ∑_{d≥0} ∑_{0≤s≤d, 3^(s+g)>2^(d+a+E)} binom(d,s) 3^(−s).

   Aquí d y s son longitud y peso antes del tramo final. El residuo anterior a las g impares es libre.

## 3. Cotas comprobables para las tres colas

Sea U(K) la suma de 3^(−s) sobre todas las palabras binarias de cualquier largo d con 3ˢ/2ᵈ>K, sin condición de llegada. Incluimos el largo cero cuando proceda.

**Longitud.** Para K=2ᴱ, E≥0, el aporte de longitud d es a lo sumo

    2^(−E) (4/5)ᴱ (39/40)ᵈ.

En efecto, cada peso es <2^(−d−E) y s>(5/8)(d+E), ya que 3⁵<2⁸. Bajo bits justos aplicar Markov a (3/2)ˢ, de media (5/4)ᵈ. Se usan (5/4)(3/2)^(−5/8)<39/40 y (3/2)^(−5/8)<4/5, comprobables elevando a ocho. Sumando las referencias, con una para E=0 y a lo sumo 2^(E−1) para E>0, se pierde a lo sumo 120·(39/40)^(D+1) al omitir palabras con tramo libre de longitud >D, pues su longitud total también supera D.

**Ganancia.** U(2/3)<100. La misma prueba da por largo d el mayorante (3/2)^(1+5/8)(39/40)ᵈ. Para K≥1 detenerse en el primer cruce de K. La suma de los pesos de los prefijos de primer cruce es ≤1/K², pues el producto de probabilidades con 3/4 para la rama impar y 1/4 para la par es 3ˢ/4ᵈ, mayor que K²·3^(−s) en el cruce, y los prefijos son incompatibles como palabras. Después del cruce, la ganancia del resto debe superar 2/3 porque el cruce no excedió 3K/2. Resulta U(K)≤100/K². Este uso del [presupuesto cuadrático](../revision20261209/ANTEPASADOS_POR_FACTOR.md) cuenta también las prolongaciones.

- Para E>E₀ la pérdida es ≤50·2^(−E₀) sumando 2^(E−1)·100·4^(−E).
- Para a>L con L≥12, aplicar U(2^(a+E)/3ᵍ). El umbral es ≥1 porque g≤6. El factor 3^(−g) deja 100·3ᵍ·4^(−a−E). Al sumar las referencias se usa 1+∑_{E≥1} 2^(E−1)4^(−E)=3/2. Hay a lo sumo binom(a−1,5) palabras finales para a>L. La pérdida es ≤150·3⁶·binom(L,5)·4^(−L−1)/(1−R), con R=(L+1)/(4(L−4)), por cociente de términos.

Con E₀=24, L=32, D=640 las tres pérdidas, redondeadas hacia arriba en unidades de 10^(−8), son 299, 1 y 1075. Se suman antes de redondear la cota por fila.

## 4. Corregir duplicaciones cuando v=0

Aquí se llega al propio P. Para p=1, g=1 y para p=3ᵍ−1 salvo g=1, se reemplaza la masa con multiplicidad de las palabras directas de hasta 17 pasos por la medida exacta de su unión. Para cada palabra compatible se calcula el resto de k módulo 3ᵉ y se cuentan una sola vez los prefijos comunes. El cálculo finito anterior contiene todas esas palabras.

Si p=3ᵍ−1, cada palabra directa larga de ganancia >1 puede llevar delante una salida impar adicional y seguirá dando un resto final compatible. La rama impar preserva el resto −1 módulo 3ᵍ. La clase de llegada de la palabra ampliada está dentro de la de la palabra original. En efecto, si el camino ampliado parte de la fila de P, también su segundo sitio está en esa fila, y la palabra restante tiene ganancia >1. La aplicación que añade la salida impar es inyectiva en las palabras y multiplica su masa por 1/3. Se pueden quitar todas esas ampliaciones a la vez, acortando si hace falta hasta una palabra que permanezca. La contribución de largos >17 se acota entonces por 2/3 de la masa con multiplicidad de esos largos. Esta corrección se aplica a la suma infinita. Al conservar enteras las cotas de error sigue valiendo la desigualdad.

Para p=2, g=1 basta mirar la tercera parte de P con P≡5 mod 9. Al retroceder por una salida impar se llegaría a un múltiplo de tres, que nunca puede conducir por inversión a P′≡2 mod 3. Por tanto hay que duplicar. Como 2P≡1 mod 3 hay que duplicar de nuevo. Desde 4P se requiere una ganancia >4. La medida de que exista tal camino es ≤1/16 por el primer cruce, antes de condicionar a un resto módulo nueve. Condicionando es ≤9/16. Las otras dos terceras partes se acotan por uno. La contribución directa es ≤2/3+(9/16)/3=41/48.

## 5. De los residuos a los enteros

El mayorante es uniforme en u y en el plazo del visitante. Para C finito bastan las clases de k módulo 3ᶜ del [clasificador](INICIO_TERNARIO.md#clasificación-exacta-para-un-plazo-finito). Las condiciones binarias fijas son independientes por el teorema chino. Esto prueba la cota finita exacta en el sentido de fracción de residuos. Para quitar el plazo en los enteros positivos se fija primero u. Cada sitio considerado es inyectivo en el índice de la progresión. Entre m≤X los posibles a<m y todos los sitios del tramo están en [1,cᵤX] para una constante fija. El [lema de imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) hace que la densidad superior de los alcanzados sólo después del plazo tienda a cero al crecer éste. La unión abarca un número fijo de sitios. Así se obtiene la densidad relativa, incluso con reloj libre, sin exigir convergencia a 1.

La [tabla](evidencia_masa_comienzos.txt) da cotas superiores de los anticipos. El peor mayorante de las 96 filas es 0,88041517 en las filas 80, 84 y 85. El peor de la base X es 0,18487328 en la fila 91. En la 27 es 0,02399142. Se han redondeado hacia abajo las garantías iniciales para los complementos.

## Verificación

Se usan enteros y fracciones. Una segunda cuenta recorre en sentido directo los z de referencia hasta E=16, contrasta palabras libres por enteros y coteja la separación del tramo final frente al recorrido directo de todas las palabras hasta largo ocho en las 96 filas. Los controles pequeños son independientes de las cotas de error, que tienen prueba escrita. La prueba de medida y los totales no están formalizados en Lean.

```sh
python3 -B masa_comienzos.py --exceso 24 --sufijo 32 --libre 640 --contraste 16 --directos 17
```
