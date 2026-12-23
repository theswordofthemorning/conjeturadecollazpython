import CodexBUltimoTipoSuficiente

/- Codex B · R247. El bloque que da el plazo más largo.
   Se leen seis letras y el resto 2 en el extremo derecho.
   La cantidad exacta de copias se obtiene con una división
   binaria del entero de entrada, sin caminar por él. -/
namespace CodexBSieteVecesADDEAD
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee Letra)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo cuenta)
open CodexBUltimoTipoSuficiente (Filas exacta afin relojes)
open CodexBCongruenciaDeTramos (distancia)
variable {x n : ℕ}
set_option maxHeartbeats 1850000

def Bloque (x : ℕ) := Filas 1271 x 6
def marca (x : ℕ) := Nat.dist (13*x) 395
def Copias (x : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Bloque x ∧ Copias (U^[6] x) n

theorem muestra : Sitio 1271 ∧ U^[6] 1271=1208 ∧ tiempo 1271 6=8 ∧ cuenta 1271 6=5 ∧
    (List.range 6).map (fun i=>lee (U^[i] 1271))=[.A,.D,.D,.E,.A,.D] := by
  decide +kernel

attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes U

theorem conoce (q : x%9=2) : Bloque x ↔ 256∣marca x := by
  rw [Bloque,exacta muestra.1 (.inl q),muestra.2.2.1,marca,←distancia]
  unfold Nat.ModEq
  norm_num
  omega

theorem residuo (q : x%9=2) : Bloque x ↔ x%2304=1271 := by
  rw [Bloque,exacta muestra.1 (.inl q),muestra.2.2.1]
  exact ⟨fun h=>Eq.symm h,fun h=>Eq.symm h⟩

theorem exacto (q : x%9=2) (h : Bloque x) :
    U^[6] x%9=2 ∧ tiempo x 6=8 ∧ cuenta x 6=5 ∧
    256*U^[6] x=243*x+395 ∧ U^[6] x<x := by
  have p : Sitio x := .inl q
  have a := h.2
  have g := afin muestra.1 p h
  obtain ⟨t,v⟩ := relojes muestra.1 p h
  obtain ⟨_,b,c,d,_⟩ := muestra
  rw [b] at a
  rw [c,d,b] at g
  have r := (residuo q).mp h
  rw [c] at t
  rw [d] at v
  omega

theorem resta (q : x%9=2) (h : Bloque x) :
    256*marca (U^[6] x)=243*marca x := by
  have t := (exacto q h).2.2.2.1
  have r := (residuo q).mp h
  unfold marca Nat.dist
  omega

theorem paso (q : x%9=2) (h : Bloque x) (n : ℕ) :
    256^n∣marca (U^[6] x) ↔ 256^(n+1)∣marca x := by
  have c : Nat.Coprime (256^(n+1)) 243 := Nat.Coprime.pow_left _ (by decide)
  rw [←Nat.mul_dvd_mul_iff_left (by decide : 0<256),resta q h,←pow_succ']
  exact ⟨c.dvd_of_dvd_mul_left,fun g=>dvd_mul_of_dvd_right g _⟩

theorem cuenta_exacta (q : x%9=2) (n : ℕ) :
    Copias x n ↔ 256^n∣marca x := by
  induction n generalizing x with
  | zero => simp [Copias]
  | succ n ih =>
    rw [Copias]
    constructor
    · rintro ⟨h,t⟩
      exact (paso q h n).mp ((ih (exacto q h).1).mp t)
    intro t
    have a := (conoce q).mpr (dvd_trans (dvd_pow_self 256 (Nat.succ_ne_zero n)) t)
    exact ⟨a,(ih (exacto q a).1).mpr ((paso q a n).mpr t)⟩

theorem termina (q : x%9=2) : ¬Copias x (marca x) := by
  intro h
  have p : 0<marca x := Nat.dist_pos_of_ne (by omega)
  exact (Nat.lt_pow_self (by decide : 1<256)).not_ge
    (Nat.le_of_dvd p ((cuenta_exacta q _).mp h))

end CodexBSieteVecesADDEAD
#print axioms CodexBSieteVecesADDEAD.muestra
#print axioms CodexBSieteVecesADDEAD.conoce
#print axioms CodexBSieteVecesADDEAD.residuo
#print axioms CodexBSieteVecesADDEAD.exacto
#print axioms CodexBSieteVecesADDEAD.resta
#print axioms CodexBSieteVecesADDEAD.cuenta_exacta
#print axioms CodexBSieteVecesADDEAD.termina

