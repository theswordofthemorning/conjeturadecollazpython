# Pandas. Cuánto tendría que durar un trayecto para romper el certificado de 4/3

Tomamos el mapa abreviado positivo, E divisiones ordinarias y O operaciones impares hasta la primera llegada a 1. Un paso abreviado consume una división. Sea L=2³⁵. El [certificado local de entradas](PANDAS_ENTRADAS.md) demuestra que en el sufijo con los últimos L impares, y en todo trayecto con menos, el residuo C cumple 1/C−3/4>1/4096. Esta nota usa ese margen directamente. No utiliza las leyes de densidad de Leen ni el récord de demoras usado por Weaver.

**Proposición.** Si alguna primera llegada a 1 tuviese residuo ≥4/3, contendría un impar x con i=O(x)>L tal que

    log₂3 < E(x)/i < log₂3 + 41/2³⁵,
    E(x) > 1 910 000 000 · ln x.

Además, todo el tramo desde x es real y terminante. La segunda cota compara pasos abreviados con el logaritmo natural de la semilla. Es condición necesaria de un fallo, sin afirmar que esos valores del reloj existan o estén excluidos. Esto sitúa la prueba local frente al estudio de los tiempos extremos de [Leen](https://doi.org/10.5281/zenodo.23268829), que proporciona cotas inferiores para la abundancia de trayectos lentos.

**Demostración.** Ordene los impares xᵢ desde el último visitado hacia atrás. Entonces Sᵢ=E(xᵢ), i=O(xᵢ) y Dᵢ=Σ_{h=1}^i 3^(h−1)/2^(S_h). El producto exacto satisface 3ⁱxᵢ/2^(Sᵢ)=1−Dᵢ>0 y ρᵢ=1/(1−Dᵢ). Si hay más de L impares y la primera llegada completa alcanza 4/3, se necesita D_final−D_L>1/4096. Para γ=41/L, supóngase que Sᵢ≥i(log₂3+γ) en todos los i>L. Entonces

    D_final−D_L ≤ (1/3) Σ_{i>L} 2^(−γi)
                = 2^(−41) / [3(2^γ−1)] < 1/5248 < 1/4096.

En efecto 2^γ−1≥γ ln 2 y ln 2>2/3 por la serie de 2·atanh(1/3). La contradicción da el i pedido. La identidad 2^(Sᵢ)=3ⁱxᵢρᵢ implica Sᵢ>i log₂3 y log₂ xᵢ < γi. Por tanto Sᵢ/ln xᵢ > L log₂3/(41 ln 2) > 1 910 000 000. Las últimas comparaciones siguen de 3¹²>2¹⁹ y ln 2<694/1000, pues la suma de los seis primeros términos de exp(694/1000) ya supera 2.

Por ejemplo, bastaría una cota puntual E(x)≤1 910 000 000 ln x para cada impar terminante con más de L impares para cerrar la ruta local. Se permite probar la cota sólo en los sufijos pertinentes. Un teorema de densidad uno para esa desigualdad dejaría abierta una excepción. La entrada 250817 tiene E=88 y O=44. Si uno de sus ancestros superara el presupuesto al llegar a 1, el x del enunciado estaría antes de esa entrada. El control anterior de carga negativa se afina aquí a una franja de anchura inferior a 1,2·10⁻⁹ alrededor de log₂3 en el promedio de divisiones por impar.

Como contraste finito, 668845, 1056939, 22244543 y 6590975 entran por primera vez bajo 393216 en 250817. Sus cargas completas son +1, 0, −1 y −4. Para 6590975 se cuentan E=126, O=65 y ρ≈1,252991811. Cada uno de los cuatro residuos está entre 1,252 y 1,253.

El [verificador entero](verificar_ventanas.py) comprueba las constantes, la suma inversa en cinco semillas y el margen de la progresión geométrica. [Lean 4.32.2](VentanasCarga.lean) certifica los dos márgenes racionales. El argumento infinito es la serie geométrica escrita arriba.
