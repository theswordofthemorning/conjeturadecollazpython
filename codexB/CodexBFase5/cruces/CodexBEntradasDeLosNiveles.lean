import CodexBDestinoDeLosNiveles
import CodexBSufijosProtegidos
import CodexBSeparacionDeOnce

/- Codex B · En las salidas de peso once se descarta la segunda
   clase de entrada de 28 mediante la igualdad que impondría
   entre dos posiciones de fecha 16. -/
namespace CodexBEntradasDeLosNiveles
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro origen cuatro)
open CodexBCincoNiveles (serie especial resto elige)
open CodexBCincoPuertas (puerta)
open CodexBDestinoDeLosNiveles (destino resto_seis)
open CodexBUltimoBrazo (V)
open CodexBIntermedioNecesario (diez)
open CodexBSeparacionDeOnce (ambas separa)
open CodexBRestosDeEntrada (clave largo veintiocho)
open CodexBTextoDeUves (enlace)
open CodexBPrevioDeV (previo)
open CodexBDosExcepciones (Cita)
open CodexBCincoCopias (Valida)
open CodexBNudoCorto (Nudo)
open CodexBCruceVeintisiete (por)
set_option maxHeartbeats 3000000
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t a x y z q j : ℕ}

theorem no_corta (h : destino x) (b : Cita r s 14 y x) : False := by
  have w := diez b.1 b.2.1 b.2.2
  obtain ⟨d,c⟩ := pow_dvd_pow 3 w
  have e := b.2.2
  rw [origen b.1,show P r (y/589824)=r+2^14*(36*(y/589824)) by unfold P;ring,
    (alzar _ _ _).1,c,V] at e
  have v := cuatro b.2.1
  have f : ∃ k, iterar 14 r + 59049*36*k=3*x+1 := by
    exact ⟨d*(y/589824),by rw [←e];ring⟩
  obtain ⟨k,m⟩ := f
  have u := (of_decide_eq_true (ambas b.1.1).2) w (by omega)
  have l : (iterar 14 r-1)/3%19683=x%19683 := by omega
  rcases h with h|h|h
  · have p := u.1
    rw [serie,show (iterar 14 r-1)/3%2187=x%2187 by omega] at p
    exact Bool.false_ne_true (p.symm.trans h)
  · apply u.2.1
    rwa [especial,resto,l,show (iterar 14 r-1)/3%729=x%729 by omega]
  have := resto_seis h
  exact u.2.2 (by omega)

theorem valores : (iterar 11 303=325 ∧ peso 11 303=7) ∧
    (iterar 11 1823=1948 ∧ peso 11 1823=7) ∧
    (iterar 11 235=253 ∧ peso 11 235=7) ∧
    (iterar 11 927=991 ∧ peso 11 927=7) ∧
    (iterar 11 297=319 ∧ peso 11 297=7) ∧
    iterar 12 1215=1948 ∧ iterar 12 1983=3178 := by decide +kernel

theorem ordena (h : por r s q y x) (b : iterar 16 y=q+2048*j) :
    V x=iterar 11 q+3^peso 11 q*j := by
  rw [←h.2.2.2,show 27=16+11 by rfl,sumar,b,(alzar _ _ _).1]

theorem no_larga (h : por r s (elige 11 (s%9)) y x) (w : peso 16 r=11)
    (b : Nudo t a z x) : False := by
  have u : a=s := b.2.1.2.symm.trans h.2.1.2
  subst a
  obtain ⟨m,c,d⟩ := clave b
  have g := largo b
  simp only [veintiocho,List.mem_cons,List.not_mem_nil,or_false] at g
  obtain ⟨j,f⟩ := h.2.2.1
  have e := ordena h f
  have o := separa h.1 b.1 w
  obtain ⟨⟨k0,v0⟩,⟨k1,v1⟩,⟨k3,v3⟩,⟨k6,v6⟩,⟨k7,v7⟩,t1,t6⟩ := valores
  rcases (CodexBArranque.rasgo (CodexBPadresAltos.todas h.2.1.1)).2.1 with l|l|l|l|l
  · rw [l,show elige 11 0=303 by decide,k0,v0] at e
    omega
  · rw [l,show elige 11 1=1823 by decide,k1,v1] at e
    rw [l,show elige 11 1=1823 by decide] at f
    rw [show puerta s=1215 by rw [puerta,l];decide] at c d
    rw [t1] at d
    omega
  · rw [l,show elige 11 3=235 by decide,k3,v3] at e
    omega
  · rw [l,show elige 11 6=927 by decide,k6,v6] at e
    rw [l,show elige 11 6=927 by decide] at f
    rw [show puerta s=1983 by rw [puerta,l];decide] at c d
    rw [t6] at d
    omega
  rw [l,show elige 11 7=297 by decide,k7,v7] at e
  omega

theorem sin_previo (h : por r s (elige (peso 16 r) (s%9)) y x) (b : destino x)
    (p : peso 16 r≠11 → serie x=true) : ¬previo x := by
  rintro ⟨d,z,e⟩
  cases d with
  | una _ _ => exact no_corta b e
  | dos _ _ =>
    by_cases w : peso 16 r=11
    · rw [w] at h
      exact no_larga h w e
    exact CodexBSufijosProtegidos.excluye (p w) (largo e)

end CodexBEntradasDeLosNiveles
#print axioms CodexBEntradasDeLosNiveles.no_corta
#print axioms CodexBEntradasDeLosNiveles.no_larga
#print axioms CodexBEntradasDeLosNiveles.sin_previo
