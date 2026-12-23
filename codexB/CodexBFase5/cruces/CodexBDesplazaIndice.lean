import CodexBCopiaDeLaCorta

/- Codex B · Un único desplazamiento del índice t alinea las
   entradas de la clase y, a pesos iguales, los 98 bits del
   paso 16. Se define sólo a partir de los dos padres. -/
namespace CodexBDesplazaIndice
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCambiaTresSiete
open CodexBMismasEntradas CodexBSelloDeEntrada
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y n m d : ℕ}

theorem corrimiento (p : m.Coprime n) (q : 1<n) (x y : ℕ) : ∃ u, x ≡ y+m*u [MOD n] := by
  obtain ⟨v,_,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime p q
  let a := n-y%n+x
  have h : m*v ≡ 1 [MOD n] := e.trans (Nat.mod_eq_of_lt q).symm
  have g : y+a ≡ x [MOD n] := by
    unfold a
    rw [←add_assoc]
    have b : y+(n-y%n) ≡ 0 [MOD n] := by
      have i := Nat.mod_lt y (by omega : 0<n)
      rw [show y+(n-y%n)=n*(y/n)+n by have := Nat.mod_add_div y n;omega,
        Nat.ModEq,show n*(y/n)+n=n*(y/n+1) by ring,Nat.mul_mod_right,Nat.zero_mod]
    simpa using b.add_right x
  exact ⟨v*a,by rw [←mul_assoc];exact g.symm.trans (by simpa using (h.symm.mul_right a).add_left y)⟩

theorem inicial (e : Parecidas (r%9) (s%9)) : sello r r%27=sello s s%27 := by
  rw [sello,sello,V,V,ajuste,ajuste]
  rcases e with a|⟨a,b⟩|⟨a,b⟩
  · rw [a];split_ifs <;> omega
  · rw [a,b];norm_num;omega
  rw [a,b];norm_num;omega

theorem alza (r t : ℕ) : sello r (P r t)=sello r r+27*(2^28*t) := by
  rw [sello,sello,V,V,P];ring

theorem ternario (e : Parecidas (r%9) (s%9))
    (j : sello r r/27 ≡ sello s s/27+2^28*d [MOD 3^23]) (t : ℕ) :
    Alinea r s (P r t) (P s (t+d)) := by
  have a := (j.mul_left' 27).add_left (sello r r%27)
  rw [Nat.mod_add_div,inicial e,mul_add,←add_assoc,Nat.mod_add_div] at a
  refine ⟨e,?_⟩
  rw [alza,alza,add_comm t d,mul_add,mul_add,←add_assoc]
  exact a.add_right _

theorem binario (p : peso 16 r=peso 16 s)
    (h : iterar 16 r ≡ iterar 16 s+3^(2+peso 16 s)*d [MOD 2^98]) (t : ℕ) :
    iterar 16 (P r t) ≡ iterar 16 (P s (t+d)) [MOD 2^98] := by
  have f (a b : ℕ) : iterar 16 (P a b)=iterar 16 a+3^(2+peso 16 a)*b :=
    (CodexBResiduoTrazo.avanza _ 16 2 _).1
  rw [f,f,p,add_comm t d,mul_add,←add_assoc]
  exact h.add_right _

def Ajustado (r s d : ℕ) :=
  (iterar 16 r ≡ iterar 16 s+3^(2+peso 16 s)*d [MOD 2^98]) ∧
  (sello r r/27 ≡ sello s s/27+2^28*d [MOD 3^23])

theorem existe (r s : ℕ) : ∃ d<2^98*3^23, Ajustado r s d := by
  obtain ⟨a,u⟩ := corrimiento (Nat.Coprime.pow (2+peso 16 s) 98 (by decide : Nat.Coprime 3 2))
    (by decide) (iterar 16 r) (iterar 16 s)
  obtain ⟨b,v⟩ := corrimiento (by decide : Nat.Coprime (2^28) (3^23)) (by decide)
    (sello r r/27) (sello s s/27)
  have h : Nat.Coprime (2^98) (3^23) := by decide
  obtain ⟨i,j⟩ := (Nat.chineseRemainder h a b).property
  exact ⟨_,Nat.chineseRemainder_lt_mul h a b (by decide) (by decide),
    u.trans ((i.symm.mul_left _).add_left _), v.trans ((j.symm.mul_left _).add_left _)⟩

end CodexBDesplazaIndice
#print axioms CodexBDesplazaIndice.corrimiento
#print axioms CodexBDesplazaIndice.ternario
#print axioms CodexBDesplazaIndice.binario
#print axioms CodexBDesplazaIndice.existe
