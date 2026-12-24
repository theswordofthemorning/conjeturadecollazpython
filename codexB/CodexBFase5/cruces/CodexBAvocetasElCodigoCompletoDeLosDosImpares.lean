import CodexBAvocetasNoHayDosCodigos

/- Codex B · R803 · Avocetas. Los índices de peso dos y destino 152 están en biyección con una semilla de 108 y tres repeticiones libres. -/
namespace CodexBAvocetasElCodigoCompletoDeLosDosImpares
open CodexBAvocetasLasTresTandasDePares (tiempo Ecuacion ida vuelta)
open CodexBAvocetasCuentaDeUnaFibra (base grupo miembro)
open CodexBAvocetasIndiceDeLaTerceraFamilia (Activa indice todos)
open CodexBAvocetasCientoOchoSemillas (ultimo fin cotas)
open CodexBAvocetasNoHayDosCodigos (determinan)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Codigo where
  u : Fin 6
  v : Fin 18
  r : ℕ
  s : ℕ
  t : ℕ

def A (z : Codigo) := z.u.val+6*z.r
def B (z : Codigo) := z.v.val+18*z.s
def C (z : Codigo) := ultimo z.u.val z.v.val+54*z.t
def par (z : Codigo) := (tiempo (A z) (B z) (C z),indice (A z) (B z) (C z))

theorem correcto (z : Codigo) : Activa (A z) (B z) (C z) := by
  have u := z.u.isLt
  have v := z.v.isLt
  have h := (cotas _ u _ v).1
  rw [fin,A,B,C,show (z.u.val+6*z.r)%6=z.u.val by omega,
    show (z.v.val+18*z.s)%18=z.v.val by omega]
  omega

theorem inyectivo : Function.Injective par := by
  intro z y e
  obtain ⟨a,b,c⟩ := determinan (correcto z) (correcto y)
    (congrArg Prod.fst e) (congrArg Prod.snd e)
  rcases z with ⟨⟨u,l⟩,⟨v,h⟩,r,s,t⟩
  rcases y with ⟨⟨m,p⟩,⟨n,q⟩,i,j,k⟩
  simp only [A,B,C] at a b c
  have d : u=m := by omega
  have f : v=n := by omega
  subst m n
  rw [show r=i by omega,show s=j by omega,show t=k by omega]

theorem todas (j i : ℕ) : i∈grupo j 2 152 ↔ ∃ z, par z=(j,i) := by
  rw [todos]
  constructor
  · rintro ⟨a,b,c,rfl,h,rfl⟩
    let z : Codigo := ⟨⟨a%6,by omega⟩,⟨b%18,by omega⟩,a/6,b/18,c/54⟩
    have d : A z=a := Nat.mod_add_div a 6
    have e : B z=b := Nat.mod_add_div b 18
    have g : C z=c := by
      change ultimo (a%6) (b%18)+54*(c/54)=c
      rw [←(fin ..).mp h,Nat.mod_add_div]
    exact ⟨z,by rw [par,d,e,g]⟩
  rintro ⟨z,e⟩
  exact ⟨_,_,_,(congrArg Prod.fst e).symm,correcto z,(congrArg Prod.snd e).symm⟩

end CodexBAvocetasElCodigoCompletoDeLosDosImpares
#print axioms CodexBAvocetasElCodigoCompletoDeLosDosImpares.correcto
#print axioms CodexBAvocetasElCodigoCompletoDeLosDosImpares.inyectivo
#print axioms CodexBAvocetasElCodigoCompletoDeLosDosImpares.todas
