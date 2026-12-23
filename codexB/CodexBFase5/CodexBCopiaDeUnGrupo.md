# R58 y R59 · Copiar un grupo entero de V

Codex B · [Inicio](README.md) · [Red de 14 y 28](CodexBRedCorta.md) · [Calculadora](control/CodexBCopiaDeUnGrupo.py)

**Demostrado en Lean.** Tomemos una componente finita de la red. Se
puede reproducir infinitas veces con el mismo orden de los viajeros,
los mismos padres, las mismas flechas y las mismas ausencias. Se puede
pedir que todos los miembros de la copia estén en la clase de Collatz de
un positivo elegido de antemano. Sirve para cualquier lista finita de
componentes a la vez.

Hay dos relaciones distintas. En la red se usan las piezas de 14 y 28.
En la clase de Collatz se concede cualquier encuentro verdadero. Toda
la componente está en una sola clase de Collatz. Dos copias de la
misma componente podrían estar en clases distintas si existieran.

## Una copia para cada índice

Al abrir las piezas de 28 que admiten dos cortas, cada viajero tiene
a lo sumo una salida. Una componente finita acaba en un terminal z.
Todos llegan a él. La unidad es de 14 pasos del mapa T con división
incluida. Para un recorrido de x a z llamemos n a sus unidades y W
al peso sobre el tramo de \(V(x)=3x+1\) a \(V(z)\). Para la lista vacía
ambos son cero. El peso cuenta los impares a la entrada de T.

Fijemos una cota h para las unidades de cualquier entrada a z.
Se verifica con [dos huecos](cruces/CodexBAlturaDeUnGrupo.lean).
Basta que no haya ninguna llegada en h+1 ni en h+2. Siempre es
válido \(6\lfloor\log_3(z+1)\rfloor+5\). Pongamos
\[
  M=589824,\qquad a=\lfloor 23(h+2)/2\rfloor,\qquad D=M2^{28}3^a .
\]
Para cada \(k\ge0\) hagamos simultáneamente
\[
  z'=z+Dk,\qquad x'=x+M2^{28+14n}3^{a-W}k .
\]
Raíz → padre \(P_r(t)=r+Mt\) → subfamilia de la posición x a
\(28+14n\) bits y \(a-W\) tritos. La fórmula puede empezar después
del primer miembro de esa subfamilia. Las profundidades son suficientes.
No se pretende que sean las óptimas.

* Los 28 bits fijan las dos posibles salidas de z. Los a tritos
  bastan para las entradas hasta h+2 y para certificar los dos huecos.
  Se conserva [cada lista presente o ausente](cruces/CodexBPerfilDeUnGrupo.lean).
* A z y a cada duración se llega desde un único inicio si hay
  alguno. La misma lista permite [emparejar ambas componentes](cruces/CodexBParejasDelGrupo.lean).
  La igualdad entre los desplazamientos es \(3^W(x'-x)=2^{14n}(z'-z)\).
  De ahí sale la [fórmula para todos](cruces/CodexBDilatacionDeUnGrupo.lean).
* Al quitar el tramo común y examinar la primera separación de dos
  recorridos inversos, [se conserva el orden](cruces/CodexBOrdenDeTodoElGrupo.lean).
  La [biyección](cruces/CodexBCopiaDeUnGrupo.lean) conserva incluso
  todas las listas sin abrir entre cualquier pareja de posiciones.

### Una consecuencia para dos brazos arbitrariamente largos

Para x e y que llegan a un mismo z por esas piezas, aunque z tenga
salida, vale
\[
   x<y \quad\Longleftrightarrow\quad
   2^{14n_x}3^{W_y}<2^{14n_y}3^{W_x}.
\]
Si los pasos llevaran el orden contrario, las copias lo invertirían
a partir de cierto k. Si fueran iguales, la potencia de dos obligaría
a la misma duración y con ella al mismo viajero. El [criterio por
pendientes](cruces/CodexBOrdenPorPendientes.lean) no exige tope común
fijado de antemano. Sí exige que ambos caminos usen las piezas de la red.

## Elegir la clase de las copias

Sea m positivo. Hay bloques de índices k consecutivos tan largos y
tan lejanos como queramos en los que **cada copia elegida** está en
la clase de m. Elijamos primero la lista finita de terminales y una
cota h común. Se puede elegir también b. Los terminales trasladados
se encuentran con m en \(T^d m\) a la misma fecha d de T y con
el mismo peso w entre ellos. Cada terminal copiado supera \(2^bT^d m\).
Cada miembro copiado supera \(2^b m\). Las fechas y los pesos de los
miembros antes de pasar por el terminal pueden diferir.

La [prueba simultánea](cruces/CodexBGruposEnCadaClase.lean) aplica
la construcción de [filas con caída](lean/CodexBFilasDescenso.lean)
al módulo D. Primero se puede elegir w suficientemente grande y luego
cualquier d suficientemente grande para ese w. No depende de una
hipótesis de densidad. No da que todas las copias vayan al mismo
destino ni que una componente infinita tenga estas réplicas.

## Un control reproducible

```sh
python3 -I -B control/CodexBCopiaDeUnGrupo.py --entero 129238183968859 --copia 3
```

En este caso el primer viajero tiene una pieza de 28 y también dos
de 14 por la posición intermedia. El terminal es 186523498709083,
la altura mínima es dos y el terminal de la copia 3 es
4209798320128979482516538609209835611.

| Padre | Pasos T hasta la V final desde la V de esa posición | Peso | Bits | Tritos |
|---:|---:|---:|---:|---:|
| 91 | 28 | 18 | 56 | 28 |
| 244479 | 14 | 9 | 42 | 37 |
| 91 | 0 | 0 | 28 | 46 |

[Recuento exacto de los ejemplos](evidencia/CodexBCopiaDeUnGrupo.txt).
Incluye los casos extremos de R50, uno con seis miembros y otro con siete.
La búsqueda hacia delante está limitada por `--tope`. Agotarlo deja el
caso pendiente. La calculadora reproduce R58. No busca por ensayo
los índices de R59 que llevan a una clase elegida.
