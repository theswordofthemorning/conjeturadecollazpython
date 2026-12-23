import CodexBComprobacionDeCita

/- Codex B · Los encuentros se parametrizan con una sola variable.
   La extensión de la partida sólo mueve el índice en la otra rama. -/
namespace CodexBFormulaDeCita
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBResiduoTrazo CodexBEncuentroDieciseis CodexBComprobacionDeCita
open CodexBArranque
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y j r s p w t u v n k : ℕ}

theorem alto (q : Padre s) : 11≤peso 16 s := by
  have a := (rasgo (CodexBPadresAltos.todas q)).2.2.2
  by_contra! h
  have g := Nat.pow_le_pow_right (by decide : 0<3) (show peso 16 s≤10 by omega)
  omega

theorem valor (q : x%modulo j 2=r) :
    iterar j x = iterar j r+3^(2+peso j r)*(x/modulo j 2) := by
  have h := (avanza r j 2 (x/modulo j 2)).1
  rw [←q,Nat.mod_add_div] at h
  rwa [←q]

theorem imagen (q : y%589824=s) (l : w≤peso 16 s) :
    iterar 16 y = iterar 16 s+3^(2+w)*(3^(peso 16 s-w)*(y/589824)) := by
  rw [←mul_assoc,←pow_add,show 2+w+(peso 16 s-w)=2+peso 16 s by omega]
  exact valor (j:=16) q

theorem residuo (q : y%589824=s) (l : w≤peso 16 s) :
    iterar 16 y ≡ iterar 16 s [MOD 3^(2+w)] := by
  rw [imagen q l]
  exact Nat.add_mul_mod_self_left _ _ _

theorem indice (q : x%modulo j 2=r) (f : y%589824=s)
    (l : peso j r≤peso 16 s) (e : iterar j x = iterar 16 y) :
    x = inicial (iterar 16 s) j r (peso j r)
      + modulo j 2*3^(peso 16 s-peso j r)*(y/589824) := by
  have p : r<modulo j 2 := q ▸ Nat.mod_lt x (by unfold modulo;positivity)
  have u : iterar j r<3^(2+peso j r) := by
    rw [add_comm,pow_add]
    exact tamano p
  rw [valor q,imagen f l] at e
  have h := congrArg (fun g=>g/3^(2+peso j r)) e
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt u,zero_add,
    Nat.add_mul_div_left _ _ (by positivity)] at h
  have a : r+modulo j 2*(x/modulo j 2)=x := by rw [←q,Nat.mod_add_div]
  rw [h,mul_add,←add_assoc,←mul_assoc (modulo j 2) (3^_)] at a
  exact a.symm

theorem dos (q : x=u+modulo j 2*v) :
    x ≡ u [MOD 2^j] := by
  rw [q,modulo,mul_assoc]
  exact Nat.add_mul_mod_self_left _ _ _

theorem tres (q : x=u+modulo j 2*3^p*n) (l : 4≤p) :
    x ≡ u [MOD 729] := by
  have a : 729∣3^2*3^p := by
    rw [←pow_add]
    exact pow_dvd_pow 3 (show 6≤2+p by omega)
  obtain ⟨d,h⟩ := a
  rw [q,modulo,mul_assoc (2^j),h,←mul_assoc, mul_comm (2^j) 729,
    mul_assoc 729, mul_assoc 729]
  exact Nat.add_mul_mod_self_left _ _ _

theorem recorte (q : x ≡ y [MOD 2^j]) (h : k≤j) :
    iterar k x ≡ iterar k y [MOD 2^(j-k)] := by
  have parte (z : ℕ) : iterar k z ≡ iterar k (z%2^j) [MOD 2^(j-k)] := by
    have a := (alzar k (z%2^j) (2^(j-k)*(z/2^j))).1
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h,Nat.mod_add_div,
      mul_left_comm (3^_) (2^(j-k))] at a
    rw [a]
    exact Nat.add_mul_mod_self_left _ _ _
  have u := parte x
  rw [show x%2^j=y%2^j from q] at u
  exact u.trans (parte y).symm

theorem misma_rama (q : x ≡ y [MOD 2^j]) (e : iterar j x = iterar j y) : x=y := by
  have v (z : ℕ) : iterar j z = iterar j (z%2^j)+3^peso j (z%2^j)*(z/2^j) := by
    have a := (alzar j (z%2^j) (z/2^j)).1
    rw [Nat.mod_add_div] at a
    exact a
  have g : x%2^j=y%2^j := q
  rw [v x,v y,g] at e
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^peso j (y%2^j)) (Nat.add_left_cancel e)
  have a := Nat.mod_add_div x (2^j)
  rw [g,h,Nat.mod_add_div] at a
  exact a.symm

end CodexBFormulaDeCita
#print axioms CodexBFormulaDeCita.alto
#print axioms CodexBFormulaDeCita.indice
#print axioms CodexBFormulaDeCita.recorte
#print axioms CodexBFormulaDeCita.misma_rama
