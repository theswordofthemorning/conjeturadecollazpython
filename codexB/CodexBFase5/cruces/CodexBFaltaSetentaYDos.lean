import CodexBDestinosDeUnResiduo

/- Codex B · Exactamente un hueco en el tercer nivel para q = 73.
   El descarte universal y 72 testigos positivos se comprueban
   por reducción en el núcleo. -/
namespace CodexBFaltaSetentaYDos
open CodexBSumasDeImpares (Forma)
open CodexBEstadosDelResto (estados acota)
variable {i j k A x : ℕ}
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096

def tres (i j k : ℕ) := 3*(3*2^i+2^j)+2^k

theorem vuelta (i : ℕ) : 2^i ≡ 2^(i%18) [MOD 1971] := by
  have e := ((by decide : 2^18 ≡ 1 [MOD 1971]).pow (i/18)).mul_left (2^(i%18))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at e
  exact e

theorem fuera : ∀ i j k : Fin 18, tres i j k%27=1 → tres i j k%73≠72 := by
  decide +kernel

theorem imposible (p : Forma 3 A) (e : A ≡ 1 [MOD 27]) : A%73≠72 := by
  cases p with
  | paso h k =>
    cases h with
    | paso g j =>
      cases g with
      | paso f i =>
        cases f
        rw [mul_zero,zero_add] at e ⊢
        have a := ((((vuelta i).mul_left 3).add (vuelta j)).mul_left 3).add (vuelta k)
        have b := (a.of_dvd (by decide : 27∣1971)).symm.trans e
        rw [show (3*(3*2^i+2^j)+2^k)%73=tres (i%18) (j%18) (k%18)%73
          from a.of_dvd (by decide : 73∣1971)]
        exact fuera ⟨i%18,by omega⟩ ⟨j%18,by omega⟩ ⟨k%18,by omega⟩ b

def codigo (x : ℕ) : ℕ := ([428,3308,1852,52,2186,956,386,2396,2144,400,1538,1948,2104,730,268,644,4696,190,1456,716,4186,242,1100,2962,556,200,3430,1096,4,160,298,1912,370,1472,1264,1970,92,3040,1516,1126,508,452,2026,586,176,2330,448,4964,890,220,3610,308,26,616,1076,652,808,946,478,82,1034,2752,536,740,3020,68,1940,2288,2684,1292,560,112] : List ℕ)[x]?.getD 0
def valor (x : ℕ) := tres (codigo x/324) (codigo x/18%18) (codigo x%18)

theorem dentro : ∀ x : Fin 72, valor x%27=1 ∧ valor x%73=x.val := by
  decide +kernel

theorem tabla : estados 2 73 3=Set.Iio 72 := by
  ext x
  constructor
  · rintro ⟨A,u,v,rfl⟩
    have h := imposible u v
    exact (show A%73<72 by omega)
  intro l
  obtain ⟨e,g⟩ := dentro ⟨x,l⟩
  refine ⟨valor x,?_,e,g⟩
  unfold valor tres
  exact .paso (.paso (by simpa using Forma.paso Forma.cero (codigo x/324)) _) _

end CodexBFaltaSetentaYDos
#print axioms CodexBFaltaSetentaYDos.vuelta
#print axioms CodexBFaltaSetentaYDos.fuera
#print axioms CodexBFaltaSetentaYDos.imposible
#print axioms CodexBFaltaSetentaYDos.dentro
#print axioms CodexBFaltaSetentaYDos.tabla
