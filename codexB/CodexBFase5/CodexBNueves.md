# Lo que sí se puede demostrar sobre los nueves

Codex B · 21 de diciembre · [Inicio](README.md) · [Filas enteras](CodexBFilasEnteras.md) · [La pregunta de Omar](../../fase5.md#la-carretera-y-el-supuesto-de-los-nueves)

**Al aumentar los bits se garantizan tantos nueves como se quiera.
Con un corte fijo hay un límite finito. El 100 % exacto de la
propiedad de fase 4 en los 6800 padres equivale a Collatz.**

La primera afirmación es incondicional. La tercera es una equivalencia.
Ninguna predice cuánto habría avanzado el programa en la próxima tanda.

## Qué se cuenta

Usamos la [definición del laboratorio](../../depuracion/fase4_20261218/ESTADO.md#cobertura-de-los-padres).
Escribimos \(M=589824\), \(P_r(t)=r+Mt\). En el árbol, raíz → padre r
→ subfamilia fijada por k bits y h tritos de t. Con \(D=2^k3^h\),
una casilla s del padre tiene todos los parámetros \(s+Dj\),
\(0\le s<D,\ j\ge0\). Cuenta si **cada** viajero de la casilla
comparte trayectoria con un positivo menor. Se admiten fechas libres.

Para dar una garantía simultánea, en cada columna s miramos los 6800
padres. Sea \(F(D)\) el número de columnas donde falla la propiedad
para al menos un padre. Una columna cuenta una sola vez, incluso si
fallan varios padres. La fracción \(F(D)/D\) acota por arriba la
fracción que falla en cualquiera de ellos. Es una magnitud matemática.
Las casillas pendientes del contador incluyen también casos cuya prueba
el algoritmo aún no encontró.

## Teorema de las dos resoluciones

**Demostrado en Lean.** Para todo N natural y toda precisión ternaria h,
\[
 k\ge120(N+6)\quad\Longrightarrow\quad
              10^N F(2^k3^h)<2^k3^h .
\]
La garantía se obtiene con descensos directos de factor **mayor que
100 000**, a una fecha común. La cota de bits es suficiente y muy
conservadora. N cuenta cifras nueve en la fracción escrita como
\(0,999\ldots\). Por ejemplo, \(N=7\) corresponde a superar
\(99,99999\,\%\). Esta cota da 1560 bits para ese ejemplo. No es
una mejora de la cifra de diciembre a 373 bits.

También se prueba, en el mismo archivo,
\[
 \begin{aligned}
  D>0&\quad\Longrightarrow\quad
      (F(D)=0\ \Longleftrightarrow\ \text{Collatz}),\\
  \neg\text{Collatz},\quad k\ge120(N+6)&\quad\Longrightarrow\quad
      0<F(2^k3^h)<2^k3^h/10^N .
 \end{aligned}
\]
Si hubiera un contraejemplo, **el mismo padre y el mismo parámetro**
testificarían la falta de cierre para todo D. Se reduce su parámetro
módulo D, sin cambiar de viajero al cambiar de nivel.

En el corte histórico \(D=2^{373}3^{14}<10^{119}\). Por integridad,
demostrar \(10^{119}F(D)<D\) ya obligaría a \(F(D)=0\).
Una población fija no tiene una sucesión infinita de mejoras estrictas.
Tampoco sabemos si el siguiente nueve estaba al alcance de la criba.

[Prueba completa](lean/CodexBPadresNueves.lean) en `permanente`,
`completo`, `tantos`, `ambos`, `fijo` y `diciembre`.
El paso del cierre de los padres a Collatz usa la reducción
[Quince menos](../../depuracion/zorro20261213/QUINCE_MENOS.md).

## Prueba del límite sin asumir Collatz

Se usan \(5n\) bits y \(5n\) pasos de T. El primer argumento vale
para **todo** \(r<M\), más que los restos del listado de padres.
Sea \(c\ge1\) el factor de descenso solicitado. Aparte quedan dos
tipos de parámetros \(0\le t<32^n\).

* Los que cumplen \(t<c\,27^n\).
* Los que admiten un \(r<M\) con más de \(3n\) impares entre las
  primeras \(5n\) decisiones de \(x=r+Mt\).

Por `CuentaTreinta.cuantos`, entre los \(32^n\) restos binarios de x
hay a lo sumo \(29^n\) de peso alto. La identidad afín mantiene el
peso al sumar \(32^n\) al origen. Como \(x<M32^n\), cada resto aparece
a lo sumo M veces. Al proyectar a \(t=\lfloor x/M\rfloor\) quedan
a lo sumo \(M29^n\) parámetros de la segunda clase. Por tanto se
apartan a lo sumo
\[
                  c27^n+M29^n .
\]

Si t está fuera de ambos conjuntos, para cualquier r se tiene
\(w=w_{5n}(x)\le3n\) y
\[
 c T^{5n}x<c\,3^w M\le c27^n M\le Mt\le x .
\]
La desigualdad estricta sale de
\(x<2^{5n}M\Rightarrow T^{5n}x<3^w M\).
El descenso vale para la **casilla entera**, por la identidad
\[
 T^{5n}(x+32^n M j)=T^{5n}x+3^w M j,\qquad c\,3^w\le t<32^n .
\]
Cada columna descartada de la garantía se divide en u columnas al
cambiar la resolución a \(D=32^nu\). Funciona para todo entero \(u>0\).

Con \(c=100000\) se cumple \(M+c<10^6\) y
\(10\cdot29^{24}<32^{24}\). Basta \(n\ge24(N+6)\). Para cualquier
\(k\ge120(N+6)\) elegimos \(n=24(N+6)\) y
\(u=2^{k-5n}3^h\). Esto da el resultado usando únicamente enteros.

[Peso y descenso](lean/CodexBNueves.lean) ·
[Cifras y refinamientos](lean/CodexBNuevesCota.lean) ·
[Tamaño del residuo](lean/CodexBResiduoTrazo.lean).
`CuentaTreinta` se toma del [suplemento de fase 4](../CodexBPaperF4/CodexBSupplementF4.zip).

## Dónde está la diferencia

| Pregunta | Respuesta |
|---|---|
| ¿Hay garantía de tantos nueves como se quiera al abrir más bits? | Sí, en los 6800 padres a la vez. |
| ¿Se habría completado el próximo nueve al corte fijo de diciembre? | La prueba no lo determina. |
| ¿Un viajero fijo puede seguir impidiendo el 100 % aunque el límite sea 1? | Sí, eso ocurriría si Collatz fuera falsa. |
| ¿Puede un viajero pasar el descenso y aun así pertenecer a una clase que no llega a 1? | Si hubiera una clase así, contendría [filas completas de ese tipo](CodexBFilasEnteras.md). |

Una columna matemáticamente fallida necesita un **mínimo de clase**
mayor que 1. Otro miembro de esa misma clase sí tiene un socio menor.
Esta distinción permite que el origen mínimo impida el cierre y
sus compañeros pasen las pruebas locales de descenso.

