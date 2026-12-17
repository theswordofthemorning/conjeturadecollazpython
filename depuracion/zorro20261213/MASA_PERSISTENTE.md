# Ratón, Leonas, Cigarras y Vicuñas · Cuánto tendría que crecer una componente persistente

16 de diciembre de 2026 · C99, B90 y A89 · [Inducción](INDUCCION_IMPARES.md) · [Conos](CONOS_UNIFORMES.md) · [Control](CONTROL_PERSISTENCIA.md) · [Evidencia](evidencia_persistencia.txt)

## Un umbral para una sola componente

T divide al par por dos y lleva al impar a (3x+1)/2. Se itera en positivos, incluso tras 1. En la [red de huellas](RED_HUELLAS.md) se admiten los lados xₗ=9l+2 e yₗ=81l+20 para 0≤l<L y todas las fechas entre 0 y H, con bajadas. Fijar un origen z≡2 módulo 9. Para 4z≤N y 16N<9L+2 definir

    M(z,L,H,N) = #{l<L : N<4xₗ y xₗ está conectado a z}.

Sólo cuentan índices izquierdos distintos. Con N=⌊9L/16⌋ corresponden a una franja de razón aproximadamente 64. H puede ser cero. Para cada tabla válida de [pesos](TABLAS_CONOS.md) con exponente s=p/q, mínimo m y máximo K se cumple

    M(z,L,H,N) > m/(5K) · (3N/(8z))ˢ.

El exponente 3/5 está certificado íntegramente en Lean. Para 91/100 se usan m=2127, K=8387342 y las 1 162 261 467 filas verificadas externamente en la sesión anterior. [UmbralPersistencia](UmbralPersistencia.lean) certifica la desigualdad entera con m sustituido por 1, suficiente para el exponente. Conservar el factor c(a) de [porPotencia](MasaCono.lean) da la versión escrita con m.

## Qué impediría una sucesión infinita

Si falla Collatz, hay un primer elegido positivo v cuyo origen z no llega a 1. En ninguna red puede conectarse con un elegido u<v. La prueba por inducción fuerte está en [existeMinimo](UmbralPersistencia.lean). Todo vínculo se conserva al ampliar L y H. Un cambio a un mínimo menor elimina definitivamente la obligación original aunque el nuevo mínimo siga pendiente.

Tomar L=2^(g+1), H=⌊6g/5⌋, N=⌊9L/16⌋. Sea B(g) el máximo del recuento anterior sobre las componentes con mínimo elegido positivo, o cero si no hay ninguna. Se incluyen mínimos antiguos de todas las franjas. **Basta que B(g)/L^0,91 se acerque a cero a lo largo de alguna sucesión de alturas que tienda a infinito.** En efecto, el mismo v de arriba estaría presente en todas las redes grandes y exigiría un cociente acotado inferiormente por una constante positiva. Con el margen estricto de la tabla también basta B(g)≤L^(0,91+o(1)) en tal sucesión. Para ello se aumenta s en un δ fijo pequeño como en [la prueba del margen](CONOS_UNIFORMES.md#5-aprovechar-el-margen) y se repite la inducción real de abajo.

Incluso se puede restringir el máximo a los mínimos v≤f(g) para cualquier f que tienda a infinito. La elección de f(g)=g, por ejemplo, conserva todo contraejemplo fijo a partir de algún punto. Es una condición suficiente. La llegada de cada origen por separado no da esa cota uniforme sobre todos los mínimos móviles. El [criterio finito](UmbralPersistencia.lean) permite distintos cortes por v. Las conclusiones asintóticas son escritas.

## Cómo trasladar las desigualdades

[Krasikov y Lagarias, §2, proposición 2.1](https://arxiv.org/pdf/math/0205002#page=3) trabajan también con visitantes cuyo recorrido permanece bajo un techo. Su cota para visitantes no se puede aplicar directamente a M, que pide la clase 2 módulo 9, una franja y conexión en una red concreta. Reutilizamos las dos ramas de sus desigualdades y cambiamos la cuenta que se propaga.

1. Elegir entre u=(2z−1)/3 y v=(8z−1)/3 un impar que z no visita. Ambos llevan a z y no hay otros impares intermedios. Si z visitara ambos, habría dos últimos impares distintos en su ciclo antes de z, contra [unica](ConosEscalas.lean). En el primer caso tomar a=2u y en el segundo a=v. Así a es aperiódico, a≡2 módulo 3, 3a≤8z y el trayecto hasta z no supera 4z. Esto incluye z periódico.
2. Para una raíz a≤N expandir mientras 4a≤N. La primera hija es 4a. La segunda es (4a−2)/3 si a≡2 módulo 9, (2a−1)/3 si a≡8 y no existe si a≡5. Cada hija llega a a en uno o dos pasos sin superar 4a. Se termina por descenso del número de visitantes libres de la raíz hasta N. Las dos ramas activas tienen visitantes disjuntos por [EntradasConos](EntradasConos.lean).
3. Al detenerse en b se tiene N/4<b≤N. Uno de b,4b,16b es un xₗ admitido. Por divisiones sólo pares lleva a b. Desde b a z cada paso tiene imagen a lo sumo N, de modo que [RedSinPlazo.siguiente](RedSinPlazo.lean) propaga todas las etiquetas dentro de la componente. [TrasladoCono](TrasladoCono.lean) certifica esta propiedad de las ramas. Las fechas del camino no se suman al plazo H.
4. Contar dentro de la franja sólo los xₗ conectados a z cuya órbita visita la raíz de la rama. En el borde hay al menos uno. En un nodo interior se pueden sumar las dos cuentas sin duplicar ningún l, como prueba [FranjaCono](FranjaCono.lean). La inducción da más de c(a)(N/a)ˢ/(5K) en cada nodo. En el borde N/a<4 y s≤1. Dentro se aplican las filas a los factores 1/4, 3/4 y 3/2. El factor 5 deja margen aun en el borde. La cuenta libre sólo ordena la inducción.

El 98,99 % observado no implica una cota de B(g). Para refutar la persistencia basta controlar la masa de los posibles mínimos antiguos, aunque sigan apareciendo muchísimos mínimos nuevos.
