# Ratón, Leonas, Cigarras y Vicuñas · Entradas del último cuarto

16 de diciembre de 2026 · C106, B97 y A96 · [Red](RED_HUELLAS.md) · [Control](control_mitad.py) · [Lean](EntradaNueva.lean) · [Evidencia](evidencia_transicion.txt)

## Una flecha que no une dos terminales antiguos

T en positivos usa x/2 en pares y (3x+1)/2 en impares, también tras 1. El límite de índices es L en ambos lados y aquí el plazo es **cero**. Para 3L/4≤k<L con k≡5 módulo 8, el elegido derecho y=81k+20 da

    s=54k+13,    n=(27k+1)/8,    y=24n+17,    s=16n+11.

Con l=9k+2≡7 módulo 8 se tiene s=6l+1, el [terminal distinguido](IndiceTerminal.lean) de l. El otro candidato 3l no puede ser terminal porque l≡3 módulo 4. Al admitir y se activa la flecha s→e(D(y)) para cualquier selector fijo de hojas e, con D(y)=(3y+1)/4. El terminal s supera todo lado del corte ⌊L/2⌋. A fecha cero todas las bajadas decrecen, así que s estaba ausente.

**Ninguna flecha del nuevo corte entra en s.** Si entrara, existiría a=24j+17 usado, con u=D(a)=18j+13 que baja hasta s. Si u=s, entonces a=72k+17. No puede ser lado por su residuo módulo 9. Un predecesor inmediato de a por bajada tendría que valer al menos (3a+1)/2>81L, pues a≡2 módulo 3 descarta la inversa de D. Si u llega a s en una sola bajada, sus únicas posibilidades aritméticas son 2s, (4s−1)/3, (3s+1)/2 y 2s+1. Ninguna es 1 módulo 3. Con dos o más bajadas, contando también D(a), se exigiría 64(s−1)≤27(a−1), imposible para a<81L. [EntradaNueva](EntradaNueva.lean) certifica la activación, la ausencia inicial y la falta de entradas, incluso con selector arbitrario.

En el grafo de terminales estos vértices tienen grado uno. Se pueden eliminar simultáneamente con su arista sin alterar la conectividad entre los demás. Esto no autoriza a eliminar las demás bajadas que activa el propio y. Tampoco asegura grado uno al permitir fechas positivas.

## Cuántos llegan a una componente fijada

Sea z≡2 módulo 9 y L=2⁶⁵d con d entero positivo. Para el lado izquierdo tomar (B,A)=(9,2) y para el derecho (81,20). Poner N=B·3⁸d y exigir 4z≤N. Para cada lado hay más de

    m/(5K) · (3N/(8z))ˢ

índices elegidos distintos k en el último cuarto, conectados a z, con Bk+A≡A módulo 81 y Bk+A≡1 módulo 16. Se usan los [pesos](TABLAS_CONOS.md) de mínimo m y máximo K. Para el lado derecho se obtienen otros tantos terminales sin entradas. Con el selector P,D,R,V por ese orden, cada flecha de la construcción apunta directamente a un terminal de la componente antigua de z.

## Construcción y verificación finita

Desde cada hoja b de la [expansión](MASA_PERSISTENTE.md#cómo-trasladar-las-desigualdades), N/4<b≤N y b≡2 módulo 3, elegir q=64+k₀ con k₀ mínimo tal que 2^k₀ b>N. Con r=8 se tiene 1/2<2^q b/(B·3^r L)≤1. Mientras la razón sea ≤3/4 aumentar q en dos y r en uno. El factor 4/3 coloca la razón en (3/4,1] tras a lo sumo dos incrementos.

Prescribir los r pasos impares en posiciones 0=p₀, 2=p₁, …, pᵣ₋₁, separadas al menos dos entre sí. Se requiere

    S = Σ 3^(r−1−i) 2^pᵢ ≡ 2^q b − 3^r A  (mod 3^(r+4)).

La derecha es unidad. Para r=8, [control_mitad.py](control_mitad.py) comprueba que con p₇≤51 se alcanzan las 354 294 unidades módulo 3¹². Primero conserva una palabra por residuo y última posición, usando S↦3S+2^p y ampliando el módulo por un factor 3. Luego evalúa la suma directamente en las 6 096 454 combinaciones de seis posiciones restantes. Con p₇≤50 falta una unidad. Para r=10 y r=9, en ese orden si hacen falta ambos, elegir la última posición en 58…61 y 53…56 respectivamente. Entre cuatro posiciones consecutivas hay dos potencias con la paridad de exponente adecuada para el resto módulo 3. Sus restos módulo 9 difieren. Elegir una cuya resta deje 3 o 6 módulo 9. Al dividir la diferencia por 3 queda una unidad para el nivel anterior. Comprobar sólo divisibilidad por 3 en esa resta sería insuficiente.

Definir x=(2^q b−S)/3^r. Es entero de clase A módulo 81. Con pᵣ₋₁≤61 la separación implica S<2⁶³ por suma geométrica. El margen estricto en el borde inferior es al menos 2⁶³, pues 2^q b y 3B·3^r L/4 son múltiplos de 2⁶³. Arriba se resta S>0. Luego x=Bk+A con 3L/4≤k<L. La ecuación 3^r x+S=2^q b impone las paridades indicadas módulo 2^q, bit a bit. Cada impar va seguido de un par, incluido el último. Los dos primeros bloques D fuerzan x≡1 módulo 16. Todos los bloques son bajadas válidas, pues D en 1 sólo podría dejar 1 y después no se podría llegar a b≥2 mediante P y D. A la izquierda k≡7 módulo 8 y k≡0 módulo 9. A la derecha k≡5 módulo 8.

La disjunción de visitantes de hojas distintas da la cota por la misma inducción de [Mitad nueva](MITAD_NUEVA.md). El selector indicado sigue todas las P y D hasta b, luego e(D(x))=e(b). Como 16N<9(L/2)+2, la construcción de [TrasladoCono](TrasladoCono.lean) ya conecta e(b) con z en el corte anterior. Para explicitarlo, uno de b,4b,16b es un lado izquierdo antiguo que hereda todas las hojas de b por P.

El control recorre para d=1 los 19 683 y 177 147 valores de b≡2 módulo 3 desde 2 hasta N, además de extremos para otros tres d. La cobertura es un cálculo finito externo. La cuenta general y el transporte son pruebas escritas. El control de grado uno es formal. Las constantes explícitas son grandes, y el argumento con [ventanas arbitrarias](PROGRESIONES_CONOS.md) también da la versión asintótica.
