import CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos

/- Codex B · R1699 · Avocetas. Si uno de los dos factores alcanza un umbral fijo mayor que uno, la identidad del determinante y el salto de una unidad limitan las dos fechas. -/
namespace CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)

theorem cota_simple (w : 1<ω) (e : 3<ω^k) (z : ω≤x) (p : x^a≤3) : a<k := by
  by_contra! t
  have f := pow_le_pow_left₀ (zero_lt_one.trans w).le z k
  exact e.not_ge (f.trans ((pow_le_pow_right₀ (w.le.trans z) t).trans p))

theorem bajos (h : Par a r b s) : factor a r^b≤3 ∧ inverso b s^a≤3 := by
  have e := producto h
  obtain ⟨x,y⟩ := multiplica h
  have f := one_le_pow₀ x.le (n:=b)
  have g := one_le_pow₀ y.le (n:=a)
  constructor
  · exact (le_mul_of_one_le_right (zero_le_one.trans f) g).trans_eq e
  exact (le_mul_of_one_le_left (zero_le_one.trans g) f).trans_eq e

theorem unidad (h : m<n) (t : m≤2^k) (u : 0<m) :
    (1:ℚ)+1/2^k≤(n:ℚ)/m := by
  have g : (m:ℚ)≤2^k := by exact_mod_cast t
  have a : (m:ℚ)+1≤n := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity),add_mul,one_mul]
  exact (add_le_add_right (by rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul];exact g) _).trans a

theorem tope_uno (h : Par a r b s) (t : a≤k) :
    (1:ℚ)+1/2^k≤factor a r := by
  have l := h.debajo.le.trans (Nat.pow_le_pow_right (by decide) t)
  have g := unidad h.debajo l (by positivity)
  push_cast at g
  exact g

theorem tope_dos (h : Par a r b s) (t : b≤k) :
    (1:ℚ)+1/2^k≤ inverso b s := by
  have g := unidad h.encima (Nat.pow_le_pow_right (by decide) t) (by positivity)
  push_cast at g
  rw [inverso,factor,inv_div]
  exact g

end CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos
#print axioms CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.cota_simple
#print axioms CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.bajos
#print axioms CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.unidad
#print axioms CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.tope_uno
#print axioms CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.tope_dos
