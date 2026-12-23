import CodexBTarjeta

/- Codex B · Cinco descartes en subfamilias más amplias. Cada
   compañero se elige por separado y se certifica a fechas fijas.
   D basta a un bit. No se suma cobertura a la fase 4. -/
namespace CodexBAmpliaSeis
open CodexBCincoDescartes CodexBPendientesImpares CodexBReduccionClasica
open CodexBSeisSubfamilias CodexBBrazosAfines
variable {r s y k h e p : ℕ}

def Valida (r s k h y e p : ℕ) :=
  0<y ∧ y<r+589824*s ∧ 2^e*3^p≤589824*(2^k*3^h) ∧
  forma e y (3^p)=forma (16+k) (r+589824*s) (3^(2+h))

instance (r s k h y e p : ℕ) : Decidable (Valida r s k h y e p) := by
  unfold Valida
  infer_instance

theorem amplia (v : Valida r s k h y e p) (n : ℕ) :
    Descarta (num (sub r s k h) n) (y+2^e*3^p*n) := by
  change Descarta (r+589824*s+589824*(2^k*3^h)*n) _
  apply CodexBTarjeta.descarta _ v.1 v.2.1 v.2.2.1
  rw [show 589824*(2^k*3^h)=2^(16+k)*3^(2+h) by rw [pow_add,pow_add];ring]
  exact (clasica ((by decide : Odd (3:ℕ)).pow) ((by decide : Odd (3:ℕ)).pow)).mpr v.2.2.2

theorem cinco (n : ℕ) :
    Descarta (num (sub 192511 0 0 9) n) (142439+2^33*3^0*n) ∧
    Descarta (num (sub 180223 1 16 0) n) (192511+2^30*3^2*n) ∧
    Descarta (num (sub 360447 0 1 0) n) (180223+2^16*3^2*n) ∧
    Descarta (num (sub 378651 4 16 0) n) (770047+2^27*3^4*n) ∧
    Descarta (num (sub 453871 4 0 14) n) (2192831+2^41*3^0*n) :=
  ⟨amplia (by decide +kernel) n, amplia (by decide +kernel) n,
   amplia (by decide +kernel) n, amplia (by decide +kernel) n, amplia (by decide +kernel) n⟩

theorem incluye (n : ℕ) :
    num B n=num (sub 192511 0 0 9) (2^31*3^3*n) ∧
    num C n=num (sub 180223 1 16 0) (2^17*3^12*n) ∧
    num D n=num (sub 360447 0 1 0) (1+2^33*3^12*n) ∧
    num E n=num (sub 378651 4 16 0) (2^22*3^10*n) ∧
    num F n=num (sub 453871 4 0 14) (3^20*n) := by
  simp only [B,C,D,E,F,parametro]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem cuatro (n : ℕ) :
    Descarta (num (sub 229375 0 1 0) n) (114687+2^16*3^2*n) ∧
    Descarta (num (sub 360447 0 1 0) n) (180223+2^16*3^2*n) ∧
    Descarta (num (sub 32767 1 1 0) n) (311295+2^16*3^2*n) ∧
    Descarta (num (sub 163839 1 1 0) n) (376831+2^16*3^2*n) :=
  ⟨amplia (by decide +kernel) n, amplia (by decide +kernel) n,
   amplia (by decide +kernel) n, amplia (by decide +kernel) n⟩

end CodexBAmpliaSeis
#print axioms CodexBAmpliaSeis.amplia
#print axioms CodexBAmpliaSeis.cinco
#print axioms CodexBAmpliaSeis.incluye
#print axioms CodexBAmpliaSeis.cuatro
