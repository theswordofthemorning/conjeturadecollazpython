# Basta un vecino al borrar dos tritos de una V

Codex B · 23 de diciembre de 2026 · R572–581 · [Inicio](README.md) ·
[Las tres copias](CodexBTresCopias.md) · [Qué es una V](CodexBMapaUniversal.md)

**Demostrado en Lean.** Las afirmaciones siguientes son equivalentes.

1. Todo entero positivo llega a 1.
2. Existen dos enteros \(R,N\ge0\) tales que, para cada \(y>N\)
   que llega a 1 y vale 2 u 8 módulo 9, hay algún entero positivo x
   que también llega a 1 y cumple
   \[
       |x-\lfloor y/9\rfloor|\le R .
   \]

En la segunda afirmación se puede exigir \(y>2\). En ese caso y es
una **primera V auténtica** de cada una de las subfamilias del
laboratorio. En el árbol de la raíz a cualquiera de los 6800 padres
\(P_r(t)=r+589824t\) y de éste a cualquier subfamilia
\(t=c+2^b3^h n\), da igual cuántos bits b y tritos h se hayan fijado.

La dirección útil va de 2 a 1. El vecino puede estar a cualquier lado
y cambiar de posición con y. No hay exigencia de encuentros en la
misma fecha. El radio se fija una sola vez. **Aún falta probar que
existe tal radio.** El recíproco inmediato permite incluso \(R=0\)
si se supone Collatz.

## Cómo se lee en el mapa

Por ejemplo, para \(y=9m+2\) o \(9m+8\), borrar los últimos dos
tritos deja m. Si R fuera 5 bastaría uno entre \(m-5\) y \(m+5\).
El 5 ilustra la regla y carece de valor probatorio.

Si hubiera un contraejemplo, para cada radio y cada umbral se
encontraría una V y por encima del umbral que llega a 1, con **todo**
el intervalo de ese radio alrededor de \(\lfloor y/9\rfloor\)
fuera de la clase de 1. También habría una posición de dos ramas que
no llega a 1 mientras todo su intervalo inferior llega a 1. En esta
última dirección la posición podría pertenecer a otro ciclo, así que
decir que es una primera V requeriría comprobar su aperiodicidad.

## La versión de varias escalas

R580. Suponer que hay dos clases. Fijar una clase positiva a, una
altura \(W\ge2\), un radio R, un umbral N y un prefijo binario r
positivo. Hay una misma V y de la clase de a, mayor que N, tal que
\(p=\lfloor y/3^W\rfloor\) empieza por r y tiene al menos N bits
adicionales. Para cada \(j=1,\ldots,W\), considerar los x con

\[
 \left|x-\left\lfloor y/3^j\right\rfloor\right|
       \le R\,3^{W-j}.
\]

- Para \(2\le j\le W\), todos esos x están fuera de la clase de a.
- Para \(j=1\) se garantiza lo mismo para los x no divisibles por 3.

La clase se fija **antes** de elegir las V. Las ventanas faltantes
pueden contener varias clases distintas. R579 permite evitar los
puntos periódicos de la clase de a aunque se desconozca el número
total de ciclos.

Por tanto bastaría hallar siempre un vecino de la misma clase en
**alguna** de esas escalas, elegida entre un número finito fijado de
antemano, respetando la restricción del primer piso. También basta
usar una sola escala fija \(3^j\) con \(j\ge2\). Permitir que la
lista o el radio crezcan sin límite con y cambia el problema.

## Prueba de la implicación difícil

Se usa cualquier propiedad P constante en cada órbita que distinga
dos clases. Para la dirección de interés, P significa «queda fuera
de la clase de a». Fijar \(W\ge2\). Alrededor de p se miran los bloques

\[
 B_h(p)=\{3^h p+z:0\le z<3^h\}.
\]

Se pide P en todos los elementos para \(h=0,\ldots,W-2\), y en
las unidades de \(B_{W-1}(p)\). Llamamos G(p) a esa condición.

### 1. Hay intervalos completos de p que cumplen G

R574–575. Una sola clase puede ocupar todos los bloques
\(B_0,\ldots,B_{W-1}\) de tantos p consecutivos como se desee, bajo
cualquier prefijo binario, incluso para los múltiplos de tres.

Para una longitud \(L+1\), escribir \(p_i=2^d m+1+i\) para
\(0\le i\le L\) y tomar \(2^d\ge(L+2)3^{W-1}\). En el bloque h, cada
punto se vuelve
\[
 2^d(3^h m)+s,\qquad s=3^h(1+i)+z,\qquad 0<s<2^d .
\]
Al dar d pasos, el término constante \(T^d s\) es una unidad menor
que \(3^u\), con u el peso de s hasta esa fecha. El multiplicador de m
es \(3^{h+u}\). Ya son preguntas de la tabla hasta \(W-1+d\) sobre un
mismo m. [R567](CodexBTresCopias.md) permite satisfacerlas todas con
la clase deseada. Así se evitan excepciones por divisibilidad por 3.

### 2. Sólo se puede salir por una posición de dos ramas

R576. Al pasar de p a \(2p+b\), un punto del bloque h tiene forma
\(2\cdot3^h p+s\) con \(0\le s<2\cdot3^h\). Los pares van a un
elemento del mismo bloque anterior. Los impares van a una unidad
del bloque siguiente.

La única salida de G está en \(B_W(p)\). Procede de un impar del
último bloque que además es una unidad. La imagen y satisface
\(2y=3x+1\), de donde \(y\bmod9\in\{2,8\}\). Si todas esas salidas
satisfacen P, ambos hijos cumplen G.

### 3. El margen evita una salida junto al borde

R572 y R577. Si para todo p el cumplimiento de G entre \(p-R\)
y \(p+R\) obligara a cumplir G en ambos hijos, un intervalo inicial
de radio \(2R+1\) se conservaría bajo cada extensión binaria.
En efecto, para un hijo y un desplazamiento de hasta \(2R+1\), al
quitar el último bit su origen queda a distancia a lo sumo \(R+1\)
del centro anterior. Hay sitio para comprobarle el radio R.

Eso dejaría P en todos los descendientes de un prefijo, lo que
contradice [R509](CodexBCadaPrefijo.md) aplicado a la otra clase.
Hay pues un p rodeado de un intervalo completo de radio R con G y
algún hijo que falla. La salida y del paso 2 está en la clase de a.

### 4. Traducción a la altura de la V

Al dividir y por \(3^j\) y a continuación por \(3^{W-j}\) se recupera
p. Mover el primer cociente hasta \(R\,3^{W-j}\) posiciones cambia el
segundo a lo sumo R. Se aplica G a ese segundo cociente. Con \(W=2\)
y \(j=2\) queda exactamente el intervalo alrededor de
\(\lfloor y/9\rfloor\).

La prueba identifica una configuración necesaria si Collatz falla.
No produce un viajero que incumpla la conjetura.

## Archivos de prueba

- [R572, margen y duplicación](cruces/CodexBElMargenQueSeMantieneAlDuplicar.lean).
- [R573, lista y columnas vecinas](cruces/CodexBUnCambioAisladoEnCualquierLista.lean).
- [R574, múltiplos de tres](cruces/CodexBElPrefijoQueAdmiteMultiplosDeTres.lean).
- [R575, bloques simultáneos](cruces/CodexBBloquesDeTresEnTodasLasEscalas.lean).
- [R576, salidas posibles](cruces/CodexBLosDosBordesDeLosBloquesCompletos.lean).
- [R577, salida de una propiedad invariante](cruces/CodexBLaPuertaDeUnaPropiedadInvariante.lean).
- [R578, ventanas inferiores](cruces/CodexBLasVentanasBajoUnaUve.lean).
- [R579, cota por clase](cruces/CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.lean).
- [R580, huecos simultáneos](cruces/CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala.lean).
- [R581, equivalencias del vecino](cruces/CodexBUnSoloVecinoAlBorrarTritos.lean).
