# Elegir el primer encuentro por adelantado

[Inicio](README.md) · [La pregunta de Omar](../../fase5.md#las-uves-y-el-vórtice) · [Dos subfamilias paralelas](CodexBVParalela.md)

Usamos aquí el mapa **clásico** C. Desde un impar a se pasa a
\(3a+1\) y desde un par se divide por dos. Una V tiene vértice
\(v\equiv4\bmod6\). Sus dos entradas son
\[
 2v\longrightarrow v\longleftarrow a,\qquad a=(v-1)/3 .
\]
En el mapa T el salto desde a incluye la división siguiente y va a
\(v/2\). Conviene distinguir las dos fechas.

## El enunciado con las elecciones en su orden

**Demostrado en Lean.** Sea v una V. Sean m y n dos fechas clásicas
elegidas independientemente desde 239 016. Las dos afirmaciones
siguientes son equivalentes.

* \(v>4\) y \(v\equiv4\) o \(16\pmod {18}\).
* Para **todo** par de restos \(r,s\bmod589824\) existen positivos x
  e y de esos restos, respectivamente, cuyos caminos llegan por
  \(2v\) y a en las fechas m y n al vértice v. En todo el rectángulo
  \(0\le i\le m,\ 0\le j\le n\) se cumple
  \[
    C^i x=C^j y\quad\Longleftrightarrow\quad (i,j)=(m,n).
  \]

Esto incluye elegir dos padres cualesquiera, incluso el mismo dos
veces. El corte de fechas es **suficiente**. La clasificación de
los vértices sí es exacta para esas fechas.
[Enunciado y prueba](lean/CodexBVDeOmar.lean).

Para un módulo \(2^J3^K>1\) sirve el corte general
\(J+2\cdot3^{J+K}+2(J+1)+3\). Así también se pueden prescribir
subfamilias a b bits y c tritos por debajo del padre, con
\(J=16+b,\ K=2+c\). Para dos precisiones diferentes se refina a los
mayores valores de J y K.

## Por qué se excluyen dos casos

* Si \(v\equiv10\bmod18\), su entrada impar a es múltiplo de tres.
  La única forma de llegar a a en \(n-1\) pasos clásicos parte de
  \(2^{n-1}a\), pues una salida impar nunca da un múltiplo de tres.
  Para \(n\ge2\) ese origen es par. Ningún padre lo admite.
* Si \(v=4\), a es 1. Llegar al 1 después de al menos dos pasos
  obliga a haber pasado por 4 antes.

En ambos casos \(4v\) sí satisface la condición y regresa a v por
dos divisiones. Se conserva la clase de reunión libre. Se cambia el
**primer** vértice.
[Excepciones y copia](lean/CodexBExcepcionV.lean).

## La construcción

El [reloj universal de 18 impares](CodexBOptimo18.md) permite pedir
\[
 T^{m-39}x=2^{20}\cdot 2v,\qquad
 T^{n-39}y=2^{20}a,
\]
con el mismo peso 18 en ambos tramos. Traducir al mapa clásico añade
18 pasos. Aún quedan 20 divisiones y la entrada final.
Los destinos altos se eligieron para que v no pueda aparecer antes.

En cualquier prefijo del camino clásico asociado a un tramo de T
con peso w y destino z se cumple \(z\le2^w C^i x\).
Se obtiene porque, contando por pasos de T, un paso par baja y
uno impar aumenta a lo sumo por un factor dos. Incluye los puntos
intermedios que el atajo omite. Aquí todos los sitios del prefijo
quedan por encima de v, pues \(4a>v\). En las divisiones finales
del lado impar se pasa por \(4a,2a,a\) sin pisar v, ya que
\(2a<v<4a\).

Si los caminos se hubiesen cruzado antes, desde ese sitio tendrían
la misma continuación. Al tener su primera visita a v por delante
tendrían que entrar por el mismo antecesor. Eso contradice que un
brazo llega por el par y el otro por el impar.

[Altura clásica](lean/CodexBAlturaClasica.lean) ·
[Unicidad del encuentro](lean/CodexBPrimeraV.lean) ·
[Construcción](lean/CodexBVPrescrita.lean).

## Qué se conserva al fijar a uno de los viajeros

**Demostrado en Lean.** Para **todo impar fijo a**, todo resto r y
toda fecha \(m\ge239016\), existe un x de ese resto que se encuentra
por primera vez con a en \(3a+1\) a fechas \((m,1)\). Sirve incluso
para \(a=1\) y para a múltiplo de tres, porque ahora el brazo impar
empieza en la propia entrada.

En este resultado \(\forall i<m,\ C^i x>3a+1\). El socio es
**mayor** que a. Si a fuese el mínimo de una clase ajena a la raíz,
podríamos traer a su primera V viajeros de todos los padres y
seguiríamos sin contradecir su minimalidad. Queda por controlar
el orden de los dos orígenes al conservar al mismo a.

[Impar fijo](lean/CodexBImparFijo.lean) ·
[Problema del menor visitante](CodexBVisitas.md).

