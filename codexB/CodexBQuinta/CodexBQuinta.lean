import CodexBNatural

/- Codex B. Del recuento de primeras bajadas de todos los menores
   a la fecha exacta, sin límite impuesto al reloj del visitante. -/
namespace CodexBQuinta
open Salidas Reinicios CodexBNatural

def primera (x j : Nat) :=
  (∃ y d, 0<y ∧ y<x ∧ iterar d y=iterar j x) ∧
  ∀ i<j, ∀ y d, 0<y → y<x → iterar d y≠iterar i x

def limpia (x W L : Nat) :=
  ∀ y, 0<y → y<x → ∃ k, 0<k ∧ k≤L ∧ iterar k y<x ∧ ∀ i<k, iterar i y≠W

theorem libre {x n L W : Nat} (p : limpia x W L) (e : iterar n x=W) :
    ¬encontro n x := by
  intro h
  obtain ⟨d,y,a,b,c,q⟩:=llegada h
  obtain ⟨k,u,_,g,t⟩:=p y a b
  exact t d (Nat.lt_of_not_ge (fun f=> Nat.not_le_of_lt g (q k f u))) (c.trans e)

theorem exacta {x n L W y d : Nat} (p : limpia x W L) (e : iterar n x=W)
    (a : 0<y) (b : y<x) (v : iterar d y=iterar (n+1) x) :
    primera x (n+1) := by
  refine ⟨⟨y,d,a,b,v⟩,?_⟩
  intro i h z f c g t
  exact libre p e ⟨i,Nat.le_of_lt_succ h,z,f,c,g,t⟩

theorem cincoA (p : limpia 19182190591 97109839871 547) :
    primera 19182190591 5 := by
  apply exacta (n:=4) (y:=14952300543) (d:=30) p <;> decide +kernel

theorem cincoB (p : limpia 985871810559 4990976040959 550) :
    primera 985871810559 5 := by
  apply exacta (n:=4) (y:=768475922431) (d:=30) p <;> decide +kernel

theorem unoA (p : limpia 88080515071 88080515071 535) :
    primera 88080515071 1 := by
  apply exacta (n:=0) (y:=73317642579) (d:=15) p <;> decide +kernel

theorem unoB (p : limpia 94530240511 94530240511 534) :
    primera 94530240511 1 := by
  apply exacta (n:=0) (y:=59014763775) (d:=13) p <;> decide +kernel

-- Certificado de una primera bajada exacta.
def tarda (x : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,y => if T y<x then decide (k=0) else tarda x k (T y)

theorem duracion {x k y : Nat} (q : tarda x k y=true) :
    0<k ∧ iterar k y<x ∧ ∀ i, 0<i → i<k → x≤iterar i y := by
  induction k generalizing y with
  | zero => simp [tarda] at q
  | succ k ih =>
    rw [tarda] at q
    split at q
    · rename_i a
      have b:=of_decide_eq_true q
      subst k
      exact ⟨by decide,a,fun i h g=>by omega⟩
    · rename_i a
      obtain ⟨_,v,s⟩:=ih q
      refine ⟨Nat.zero_lt_succ _,v,?_⟩
      intro i u w
      cases i with
      | zero => omega
      | succ i =>
        by_cases z : i=0
        · subst i; exact Nat.le_of_not_gt a
        · exact s i (by omega) (by omega)

theorem necesaria {x y k : Nat} (b : 0<y) (h : y<x) (q : tarda x k y=true)
    {W L : Nat} (a : limpia x W L) : k≤L := by
  obtain ⟨i,u,v,t,_⟩:=a y b h
  exact Nat.le_trans (Nat.le_of_not_gt (fun f=>Nat.not_le_of_lt t
    ((duracion q).2.2 i u f))) v

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem demora :
    tarda 19182190591 547 14500812391=true ∧
    tarda 985871810559 550 898696369947=true ∧
    tarda 88080515071 535 83987887551=true ∧
    tarda 94530240511 534 83987887551=true := by
  decide +kernel

#print axioms libre
#print axioms exacta
#print axioms cincoA
#print axioms cincoB
#print axioms unoA
#print axioms unoB
#print axioms duracion
#print axioms necesaria
#print axioms demora
end CodexBQuinta
