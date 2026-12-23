import CodexBSinDesvio

/- Codex B · Tras dos pasos pares, una segunda racha de impares
   preserva la lista completa de los compañeros bajo el margen b. -/
namespace CodexBDespuesDeLaV
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBCuatroViajeros (origen)
open CodexBEncuentroDieciseis (viajero)
open CodexBImpulsoDelUltimo (racha)
open CodexBUnicaEnLaCapa (unica alto)
open CodexBSinDesvio (sin_desvio)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m b i j x y L v t : ℕ}
set_option maxHeartbeats 2600000

theorem cuatro (u : 2^m∣x+1) (d : 4∣iterar m x) :
    4*iterar (m+2) x = iterar m x ∧ peso (m+2) x=m := by
  rw [sumar,Cota.sumaPeso,(racha u le_rfl).2]
  simp only [iterar,peso,T]
  split_ifs <;> omega

theorem recupera (a : 7≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (q : y<x) (l : 2^t∣iterar (m+2) x+1)
    (f : iterar j y = iterar (m+2+t) x) (w : peso j y≤m+t+b) :
    ∃ n, j=n+t ∧ iterar n y = iterar (m+2) x ∧ peso j y=peso n y+t := by
  have E := (cuatro u d).1
  have g := alto (by omega : 5≤m) u
  obtain ⟨c,C⟩ := u
  obtain ⟨r,R⟩ := l
  rw [sumar] at f
  have s := ImparesSocio.mas_largo R (by omega : y < iterar (m+2) x) f
  obtain ⟨n,N⟩ := Nat.exists_eq_add_of_le s.le
  rw [add_comm] at N
  rw [N,sumar] at f
  rw [N,Cota.sumaPeso] at w
  have A := RelojPar.estrecha R f
  have M := Cota.tope t (iterar n y)
  have H : t-peso t (iterar n y)=0 := by
    by_contra! H
    have P := ImparesSocio.racha C
    rw [e] at q C
    exact sin_desvio a C q (by omega : 0<t-peso t (iterar n y)) (by omega) (by omega) A
  rw [H] at A
  unfold RelojPar.banda at A
  exact ⟨n,N,by omega,by rw [N,Cota.sumaPeso];omega⟩

theorem aislada (a : 7≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (p : viajero y) (q : y<x) (l : 2^L∣iterar (m+2) x+1)
    (A : i≤m+2+L) (f : iterar j y = iterar i x) (w : peso j y≤peso i x+b) :
    y=x/2 ∧ m+2 ≤ i ∧ j+1 = i ∧ peso j y=peso i x := by
  have D := CodexBLongitudDelVector.punto u d (by omega)
  have F : peso (m+1) (x/2)=peso (m+2) x := by
    have := congrArg Prod.snd D.2
    simp only [Prod.snd_sub,CodexBCartografia.marca] at this
    omega
  rcases le_or_gt i (m+2) with H|H
  · obtain ⟨rfl,rfl,rfl⟩ := unica (by omega) u d e p q H f w
    exact ⟨rfl,le_rfl,rfl,F⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le H.le
  have h := dvd_trans (Nat.pow_dvd_pow 2 (by omega : t≤L)) l
  have c := (cuatro u d).2
  rw [Cota.sumaPeso,(racha h le_rfl).2,c] at w
  obtain ⟨n,N,E,B⟩ := recupera a u d e q h f w
  obtain ⟨_,U,V⟩ := unica (by omega) u d e p q le_rfl E (by omega)
  refine ⟨U,by omega,by omega,?_⟩
  rw [B,Cota.sumaPeso (m+2),(racha h le_rfl).2,U,V,F]

end CodexBDespuesDeLaV
#print axioms CodexBDespuesDeLaV.cuatro
#print axioms CodexBDespuesDeLaV.recupera
#print axioms CodexBDespuesDeLaV.aislada
