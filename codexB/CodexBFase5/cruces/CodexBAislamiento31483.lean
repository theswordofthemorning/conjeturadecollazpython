import CodexBLotes31483
import CodexBDosRectas17

/- Codex B · Todo contacto de A con un viajero se controla desde
   alguna de las dos posiciones finales. -/
namespace CodexBAislamiento31483
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo CodexBPrueba31483 CodexBDosRectas17
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y n z s h j u i k : ℕ}

theorem filtro (p : viajero y) (f : y%1179648=s) : controla s=true := by
  have t := List.all_eq_true.mp CodexBLotes31483.todos _ p
  rw [ambos,Bool.and_eq_true] at t
  rcases show s=y%589824 ∨ s=y%589824+589824 by omega with a|a
  · exact a.symm ▸ t.1
  exact a.symm ▸ t.2

theorem once (p : viajero y) (f : y%1179648=s) : 11≤peso 17 s := by
  have g := CodexBFormulaDeCita.alto (s:=y%589824) p
  have a : s%589824=y%589824 := by omega
  have b := (expresa (J:=16) (K:=2) (x:=s) (r:=y%589824)
    (Nat.mod_lt _ (by decide)) a).1
  rw [show 17=16+1 by decide,Cota.sumaPeso,b]
  omega

theorem conoce (f : y%1179648=s) (h : j≤17) :
    iterar j y ≡ iterar j s [MOD M (peso j s)] := by
  have v : y=s+2^j*(2^(17-j)*(9*(y/1179648))) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h,←mul_assoc (2^17),←f]
    exact (Nat.mod_add_div y _).symm
  have d : 3^(2+min 11 (peso j s))∣3^(2+peso j s) := pow_dvd_pow _ (by omega)
  apply Nat.ModEq.of_dvd d
  rw [v,(Reinicios.alzar _ _ _).1,add_comm 2,pow_add,
    show 3^peso j s*(2^(17-j)*(9*(y/1179648)))=3^peso j s*3^2*(2^(17-j)*(y/1179648)) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem extremo (p : viajero y) (f : y%1179648=s) :
    iterar 17 y%1594323 = iterar 17 s%1594323 := by
  have v := conoce f le_rfl
  rw [M,min_eq_left (once p f)] at v
  exact v

theorem sale (p : viajero y) (l : j≤17) (e : iterar j y=G n) :
    (j=0 ∧ y=G n) ∨ (j=17 ∧ y=A n) := by
  have v := datos (filtro p rfl)
  by_cases b : j=0
  · rw [b,iterar] at e
    exact .inl ⟨b,e⟩
  by_cases t : j=17
  · subst j
    have q := extremo p rfl
    rw [e,G,Nat.add_mul_mod_self_left] at q
    have d := v.2.2.2 (.inl q.symm)
    right
    refine ⟨rfl,?_⟩
    have g : y=A (y/1179648) := by rw [A,←d,Nat.mod_add_div]
    have c := e
    rw [g,pasoA,G,G] at c
    rw [show y/1179648=n by omega] at g
    exact g
  have a := conoce (y:=y) rfl l
  rw [e] at a
  have d : M (peso j (y%1179648))∣1594323 :=
    pow_dvd_pow 3 (show 2+min 11 (peso j (y%1179648))≤13 by omega)
  have w : G n ≡ 42553 [MOD (1594323:ℕ)] := Nat.add_mul_mod_self_left _ _ _
  exact False.elim (v.1 j (by omega) (by omega) (a.symm.trans (w.of_dvd d)))

theorem coincide (u : n ≡ k [MOD 177147]) (l : j≤16) :
    iterar j (A n)%1594323 = iterar j (A k)%1594323 := by
  have v (b : ℕ) : iterar j (A b)%1594323 = iterar j (A (b%177147))%1594323 := by
    have f : A b=A (b%177147)+2^j*(1594323*(2^(17-j)*(b/177147))) := by
      rw [mul_left_comm (1594323:ℕ),←mul_assoc,←pow_add,Nat.add_sub_of_le (show j≤17 by omega)]
      unfold A
      omega
    rw [f,(Reinicios.alzar _ _ _).1,mul_left_comm (3^_) 1594323,Nat.add_mul_mod_self_left]
  rw [v n,v k,show n%177147=k%177147 from u]

theorem ninguna (p : viajero y) (u : n ≡ 0 [MOD 177147]) (l : j≤16) :
    iterar j (A n)≠iterar 17 y := by
  intro e
  have f := (datos (filtro p rfl)).2.1 j l
  apply f
  rw [←coincide u l,e,extremo p rfl]

theorem anterior (p : viajero y) (u : n ≡ 52923 [MOD 177147]) (l : j≤16)
    (e : iterar j (A n) = iterar 17 y) : j=0 ∧ y%1179648=31483 := by
  have h := datos (filtro p rfl)
  have q := coincide u l
  rw [e,extremo p rfl] at q
  have a : j=0 := by_contra fun b=>h.2.2.1 j (by omega) l q.symm
  rw [a,iterar] at q
  exact ⟨a,h.2.2.2 (.inr q)⟩

end CodexBAislamiento31483
#print axioms CodexBAislamiento31483.sale
#print axioms CodexBAislamiento31483.ninguna
#print axioms CodexBAislamiento31483.anterior
